import Conjectures.Goldbach.AlreadFieldsFixed.EffectiveLifting
import Conjectures.Goldbach.AlreadFieldsFixed.SubfieldTransfer

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 按素数幂及坐标层数定义权重，以加权消失阶表达递推所需的条件。 -/

/- P.M81933 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector maxIdealId)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S]
/-- 逐点定义index。 -/
def index (Γ : ℕ) (I : ProjH fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v => p ^ v.1.2 * (Γ - 2 * v.1.2)) I
/-- 以求和定义filter3。 -/
def filter3 [Fintype κ] (x : Pt p ι S) (ν : Matrix ι κ (WittVector p S)) (Q : MatCoeffCarrier K (m + 1) ι) :
    psIdl S fun _ : κ => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) + ∑ k,
      WittVector.map C (ν l k) * aevalId p (fun _ : κ => m + 1) S k) Q
/-- 要求属于给定集合。 -/
def SmH (Γ θ : ℕ) (x : Pt p ι S) (Q : MatCoeffCarrier K (m + 1) ι) (𝔅 : Submodule K S) : Prop :=
  ∀ I, index p m Γ I < θ * p ^ m → (shift p m x Q).coeff I ∈ 𝔅
/-- 要求OfEquivEquivCond等条件同时成立。 -/
def FilterAevalEqCond (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (c : ℕ)
    (a : WittVector p S) : Prop :=
  OfEquivEquivCond p K (m + 1) w c a ∧ ∃ a', a * a' = 1 ∧ OfEquivEquivCond p K (m + 1) w c a'
/-- 要求domDeg的上界。 -/
def FilterAevalEqCond_2 (B T : ℕ) (Q : MatCoeffCarrier K (m + 1) ι) : Prop := ∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) →
  ∀ I ∈ (filter3 p m (aevalId p (fun _ : ι => m + 1) K)
      (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q).support,
    domDeg p I () ≤ T * p ^ m
/-- 要求所需的E存在。 -/
def AevalEqMatrixDependent_2 {σ ν : Type} [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ k : ℕ)
    (Q : MatCoeffCarrier K (m + 1) (σ ⊕ ν)) : Prop :=
  ∃ E ≤ k, (mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (matrixDependent ρ)).coeff
      0 ^ (E * p ^ m) * Q ∈
    maxIdealId p K (m + 1) θ k (fun i => mvPolyWittVector p K (aevalId p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) * smDep
        p _ K 1 k
end Defs
/-- 要求所需的Q存在。 -/
def ChartVanishingPolynomial : Prop := ∀ (p : ℕ) [Fact p.Prime] (K σ ν : Type) [Field K] [CharP K p] [Fintype σ]
    [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (g δ l y B : ℕ),
      0 < card ν →
  card (σ ⊕ ν) ≤ g → (∀ i, (ρ i).totalDegree ≤ 2 ^ δ) → 2 * 2 ^ l ≤ p → B ≤ 2 ^ l → y + 4 ≤ l →
  (g + 1) * (3 * l + δ + 10 * g + 30) ≤ 2 ^ y →
    ∃ Q, SupportNatAbsCond p (2 ^ l) K ρ (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10))
        (card ν * (l - y - 4)) Q ∧
      AevalEqMatrixDependent_2 p (2 ^ l) ρ (card ν * (l - y - 4))
          (10 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) Q ∧
      FilterAevalEqCond_2 p (2 ^ l) B (l + g * (10 * g + 15 + y)) Q
/-- 要求所需的M存在。 -/
def PrimeCharPCond_19 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ : ℕ) (K κ μ : Type) [Field K] [CharP K p]
    [Fintype κ] [Fintype μ]
  [DecidableEq κ] [DecidableEq μ], 2 * m ≤ Γ → ∃ M : (ProjH fun _ : κ => m + 1) →
      (ProjH fun _ : μ => m + 1) → MatCoeffCarrier K (m + 1) (κ × μ),
    (∀ I' I, ∀ b ∈ (M I' I).support, (∀ i, ∑ k, domDeg p b (i, k) = domDeg p I' i) ∧
        (∀ k, ∑ i, domDeg p b (i, k) = domDeg p I k) ∧
      index p m Γ I' + 2 * Finsupp.weight (fun v => v.1.2 * p ^ v.1.2) b ≤ index p m Γ I) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (a : Matrix κ μ (WittVector p S))
        (I : ProjH fun _ : μ => m + 1),
      (∀ (ι : Type) (x : Pt p ι S) (ν : Matrix ι κ (WittVector p S)) (Q : MatCoeffCarrier K (m + 1) ι),
        (filter3 p m x (ν * a) Q).coeff I =
          ∑ I' ∈ (filter3 p m x ν Q).support,
              (filter3 p m x ν Q).coeff I' * ev K _ (fun q => a q.1 q.2) (M I' I)) ∧
      ∀ (x : Pt p κ S) (Q : MatCoeffCarrier K (m + 1) κ), (filter3 p m x a Q).coeff I =
        ∑ I' ∈ (shift p m x Q).support, (shift p m x Q).coeff I' * ev K _ (fun q => a q.1 q.2)
            (M I' I)
/-- 要求系数的上界。 -/
def PhaseSurjectiveSurjectivePhaseData : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S κ : Type) [Field K] [CharP K p]
    [CommRing S] [Algebra K S]
  (Φ : ℤ → Submodule K S) (ω : (inrE fun _ : κ => m + 1) → ℤ), Monotone Φ → (1 : S) ∈ Φ 0 →
  (∀ a b, Φ a * Φ b ≤ Φ (a + b)) →
  let N : ℤ → WittVector p (psIdl S fun _ : κ => m + 1) → Prop := fun γ a => ∀ j ≤ m, ∀ I,
    (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))
  (∀ γ a b, N γ a → N γ b → N γ (a + b) ∧ N γ (-a)) ∧
      (∀ γ γ' a b, N γ a → N γ' b → N (γ + γ') (a * b)) ∧
    ∀ (ι : Type) (γ : ι → ℤ) (η : Pt p ι (psIdl S fun _ : κ => m + 1)), (∀ l, N (γ l) (η l)) →
      ∀ (I' : ProjH fun _ : ι => m + 1) I, (ev K _ η (monomial I' 1)).coeff I ∈
        Φ (Finsupp.weight ω I - Finsupp.weight
            (fun v => (p : ℤ) ^ v.1.2 * (γ v.1.1 - 2 * v.1.2)) I')
/-- 要求所需的g存在。 -/
def AddSubgroupMvPolyCond : Prop := ∀ (A ι : Type) [CommRing A] [Fintype ι] [DecidableEq ι]
    (Φ : ℕ → AddSubgroup A) (c t : ℕ)
  (h : ι → MvPolynomial ι A) (B : Matrix ι ι A), Monotone Φ → (1 : A) ∈ Φ 0 →
  (∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) →
      (∀ i, (h i).coeff 0 = 0 ∧ ∀ a, (h i).coeff a ∈ Φ c) →
  (∀ i j, B i j ∈ Φ c) → B * (Matrix.of fun i j => (h i).coeff (Finsupp.single j 1)) = 1 →
    ∃ g : ι → MvPolynomial ι A, ∀ i, (g i).coeff 0 = 0 ∧
        (∀ a, (g i).coeff a ∈ Φ (3 * c * a.degree)) ∧
      (∀ a ∈ (aeval g (h i) - X i).support, t < a.degree) ∧ ∀ a ∈ (aeval h (g i) - X i).support,
          t < a.degree
/-- 要求两项为零。 -/
def MvPolyTotalDegreeCond_15 : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (A : Finset K) (d t : ℕ)
    (f : MvPolynomial ι K),
  f.totalDegree ≤ d → card ι * d < A.card * t →
  (∀ a : ι → K, (∀ l, a l ∈ A) → ∀ b ∈ (aeval (fun l => C (a l) + X l) f :
      MvPolynomial ι K).support, t ≤ b.degree) → f = 0
/-- 要求属于submodAux_17。 -/
def PrimeCharPCond_20 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ B T d c : ℕ) (K S ι κ η : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [Fintype κ] [DecidableEq κ] (Q : MatCoeffCarrier K (m + 1) ι) (x : Pt p ι S)
  (ν : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : ProjH fun _ : κ => m + 1) (k : κ), 2 * m ≤
      Γ → B < p →
  2 * card ι * d < B → Q ∈ smDep p _ K 1 d → FilterAevalEqCond_2 p m B T Q →
      (∀ l a, OfEquivEquivCond p K (m + 1) w c (ν l a)) →
  SmH p m Γ θ x Q 𝔅 → index p m Γ I < (θ + 1) * p ^ m → (T + 1) * p ^ m ≤ domDeg p I k →
    (filter3 p m x ν Q).coeff I ∈ 𝔅 * submodAux_17 p K (m + 1) w (c * d : ℕ)
/-- 要求属于submodAux_57。 -/
def PrimeCharPCond_56 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type) [Field K]
    [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ ν)) (x : Pt p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (𝔅 : Submodule K S)
  (I : ProjH fun _ : κ => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k →
      (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ smDep p _ K 1 k → AevalEqMatrixDependent_2 p m ρ t k Q →
      (∀ l, OfEquivEquivCond p K (m + 1) w c (x l) ∧ ∀ a, OfEquivEquivCond p K (m + 1) w c (v l a)) →
  FilterAevalEqCond p m K w c (mvPolyWittVector p K x (matrixDependent ρ)) → SmH p m Γ θ x Q 𝔅 →
      index p m Γ I < (θ + 1) * p ^ m →
  ∑ a ∈ Aᶜ, domDeg p I a + 3 * p ^ m ≤ t * p ^ m → (filter3 p m x v Q).coeff I ∈
    (𝔅 ⊔ submodAux_57 p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (mvPolyWittVector p K x (ρ i.1)) fun a => ∑ l, mvPolyWittVector p K x (pderiv l (ρ i.1)) * v l a) *
      submodAux_17 p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)
/-- 要求属于Submodule.span。 -/
def PrimeCharPCond_53 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : MatCoeffCarrier K (m + 1) ι) (e : ι → ℤ)
      (x u' t : Pt p ι S) (u : WittVector p S)
  (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S)) (w : η → WittVector p S)
  (𝔅 : Submodule K S)
  (I : ProjH fun _ : κ => m + 1), 2 * m + 2 ≤ Γ → m + θ + D + N + ε + card ι + ∑ l, (e l).natAbs ≤ k →
      Q ∈ smDep p _ K 1 k →
  SubmodDepWittVectorCond p m K Q D k e ε N → (δ = 1 ∧ ε = 0 ∨ δ = 0 ∧ ∀ a, y (none, a) = 0) →
      (∀ l, t l * u' l = u ^ ε) →
  (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) →
  (∀ l a, u * v l a = x l * (u * y (some l, a) + e l * y (none, a))) → FilterAevalEqCond p m K w c u →
  (∀ l, FilterAevalEqCond p m K w c (x l)) → (∀ i, OfEquivEquivCond p K (m + 1) w c (y i)) → SmH p m Γ θ x Q 𝔅 →
  index p m Γ I < (θ + 1) * p ^ m → u.coeff 0 ^ ((N + δ) * p ^ m) * (filter3 p m x v Q).coeff I ∈
    Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} *
      submodAux_17 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
          ((k + 2) ^ 10 : ℕ) ⊔
    𝔅 * submodAux_17 p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)
/-- 要求属于Submodule.span。 -/
def PrimeCharPCond_34 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N j T y G s : ℕ) (K S : Type) [Field K]
    [CharP K p] [Field S]
  [Algebra K S] (a b : Fin N × Fin N → WittVector p S) (v : WittVector p S) (σ : Fin N → ℕ)
  (I : ProjH fun _ : Fin N × Fin N => m + 1), v.coeff 0 ≠ 0 → (∀ q, a q * v ^ σ q.2 = b q) →
      (∀ q, q.2 < q.1 → b q = 0) →
  (∀ k, σ k ≤ s) → 2 * Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I < p ^ m →
      (∀ i, ∑ k, domDeg p I (i, k) ≤ T * p ^ m) →
  (∀ k, ∑ i, domDeg p I (i, k) ≤ T * p ^ m) →
  (N - j) * T * p ^ m ≤ ∑ i : Fin N with j ≤ i.val, ∑ k, domDeg p I (i, k) + y * p ^ m →
  ∑ k, σ k * ∑ i, domDeg p I (i, k) + s * p ^ m ≤ G * p ^ m →
    v.coeff 0 ^ (G * p ^ m) * ev K _ a (monomial I 1) ∈
      Submodule.span K {(∏ i : Fin N with j ≤ i.val,
          (b (i, i)).coeff 0) ^ ((T - 2 * y - 1) * p ^ m)} *
        submodAux_17 p K (m + 1) (fun o : Option (Fin N × Fin N) => o.elim v b) (G + N * T : ℕ)
/-- 要求所需的e存在。 -/
def PrP11 (G : ℕ → ℕ → ℕ) : Prop := ∀ m d : ℕ, ∃ e ≤ G m d, ∀ (p : ℕ) [Fact p.Prime], G m d < p →
  ∀ (K S ι : Type) [Field K] [CharP K p] [Infinite K] [CommRing S] [Algebra K S] [Fintype ι]
      [DecidableEq ι]
    (Q : MatCoeffCarrier K (m + 1) ι) (x : Pt p ι S) (𝔅 : Submodule K S) (l : ι) (t : ℕ), Q ≠ 0 →
        (∀ a ∈ Q.support, ∀ i, domDeg p a i ≤ d * p ^ m) →
    (∀ I, idlEqP p 1 I ≤ ((card ι - 1) * d + 1 : ℕ) → (shift p m x Q).coeff I ∈ 𝔅) →
    (x l).coeff 0 ^ (e * p ^ m) ∈ Submodule.span K {(x l).coeff 0 ^ ((e + t) * p ^ m)} *
      submodAux_17 p K (m + 1) (fun _ : Unit => WittVector.teichmuller p ((x l).coeff 0))
          (G m d * (t + 1) : ℕ) ⊔
      𝔅 * submodAux_17 p K (m + 1) x (G m d * (t + 1) : ℕ)
/-- 要求该结论。 -/
def NcardCondCardCondCond : Prop := ComputableAddSubgroupCond → PrimeCharPCond_29 → ChartVanishingPolynomial
/-- 要求PrimeCharPCond_19。 -/
def ArithFixedDegreeCond_9 : Prop := PhaseSurjectiveSurjectivePhaseData → PrimeCharPCond_19
/-- 要求PrimeCharPCond_20。 -/
def ArithFixedDegreeCond_2 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PrimeCharPCond_19 → MvPolyTotalDegreeCond_15 → PrimeCharPCond_20
/-- 要求PrimeCharPCond_56。 -/
def ArithFixedDegreeCond_10 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCond_19 → AddSubgroupMvPolyCond →
    PrimeCharPCond_56
/-- 要求PrimeCharPCond_53。 -/
def ArithFixedDegreeCond_16 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCond_19 → PrimeCharPCond_53
/-- 要求PrP11。 -/
def ArithFixedDegreeCond : Prop := UniformlyEncardCond.PrimeCharPCond_2 → MonotoneCondCond → (∀ a, PrimeCharPCond_28 a (exLogCard a 1)) →
  PrP11 fun m d => exLogCard (m + 2) 2 d
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial NumberField Module APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm modularCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps Arithmetic.RelativeForm
open Arithmetic.One (lead AbsValMatrixCond MatrixLeadCond_2 factorialAux_3)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open AbcStatement (ht)
open Fintype (card)
/-- 汇集kind、real等数据。 -/
structure DepTauDep (ι : Type) where
  kind : Fin 3
  real : Bool
  e : ι → ℤ
  i₀ : ι
/-- 要求κ.e等条件同时成立。 -/
def DepTauDep.ShiftCond {ι : Type} (κ : DepTauDep ι) (W : ℕ) : Prop :=
  (∀ l, (κ.e l).natAbs ≤ W) ∧ (κ.kind = 0 → κ.e = 0) ∧ (κ.kind = 1 → κ.e κ.i₀ ≠ 0)
/-- 以求和定义valuationEqOne_2。 -/
def DepTauDep.valuationEqOne_2 {ι : Type} [Fintype ι] (κ : DepTauDep ι) (D W : ℕ) : ℕ :=
  ![0, D + 2 * ∑ l, (κ.e l).natAbs + 1, W + ∑ l, (κ.e l).natAbs] κ.kind
/-- 汇集j₁、π等数据。 -/
structure ShapeKind (s r : ℕ) (φ : Type) where
  j₁ : ℕ
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  σ : ℕ → Fin (s + r) → ℕ
  y : ℕ → ℕ
  G : ℕ → ℕ
  shape : φ → DepTauDep (Fin s ⊕ Fin r)
  l₁ : Fin s ⊕ Fin r
/-- 汇集x、ν等数据。 -/
structure IterateClass (s r : ℕ) (φ R : Type) where
  x : Fin s ⊕ Fin r → R
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) R
  u : Bool → R
  v : Bool → R
  u' : φ → Fin s ⊕ Fin r → R
  t : φ → Fin s ⊕ Fin r → R
  y : Fin (s + 1) → φ → Option (Fin s ⊕ Fin r) × Fin (s + r) → R
  b : Fin (s + 1) → φ → Fin (s + r) × Fin (s + r) → R
  β : Option (Fin (s + 1)) → φ → R
/-- 由Option构造LeadCarrier。 -/
abbrev LeadCarrier (s r : ℕ) : Type := ((Option (Fin s ⊕ Fin r) ⊕ (Fin s ⊕ Fin r)) ⊕ Option
    (Fin s ⊕ Fin r) × Fin (s + r)) ⊕
  Option (Fin (s + r) × Fin (s + r))
namespace ShapeKind
variable {s r : ℕ} {φ R : Type} [CommRing R] (P : ShapeKind s r φ) (z : IterateClass s r φ R)
/-- 按条件分段定义fldE。 -/
def fldE (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l k =>
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then z.ν l ⟨k, h.2⟩ else if l = P.π j k then 1 else 0
/-- 逐点定义evalE2。 -/
def evalE2 (j : Option (Fin (s + 1))) (f : φ) : LeadCarrier s r → R :=
  Sum.elim (Sum.elim (Sum.elim (fun o => o.elim (z.u (P.shape f).real) (z.u' f)) (z.t f))
      (z.y (j.getD 0) f))
    fun o => o.elim (z.v (P.shape f).real) (z.b (j.getD 0) f)
/-- 要求z.v恒等式。 -/
def SignVec (D W T e t : ℕ) : Prop := z.v false = 1 ∧ ∀ f,
    let κ := P.shape f; let u := z.u κ.real; let v := z.v κ.real
  (∀ l, z.x l * u ^ (-κ.e l).toNat = u ^ (κ.e l).toNat * z.u' f l ∧
    z.t f l * z.u' f l = u ^ if κ.kind = 2 then 1 else 0) ∧
  z.β none f = z.x P.l₁ ^ (if 0 ≤ κ.e P.l₁ then e + t else e) ∧ ∀ j : Fin (s + 1),
    (κ.kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) ∧ (∀ q, q.2 < q.1 → z.b j f q = 0) ∧
    (∀ l k, u * v ^ P.σ j k * P.fldE z j l k =
      ∑ i, (u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)) * z.b j f (i, k)) ∧
    z.β (some j) f * u ^ κ.valuationEqOne_2 D W * v ^ P.G j =
      (∏ l, z.x l) ^ D * (∏ i : Fin (s + r) with j.val ≤ i.val,
          z.b j f (i, i)) ^ (T - 2 * P.y j - 1)
/-- 要求z.x等条件同时成立。 -/
def FieldEqSubmatrixCond (q : R → Prop) : Prop := (∀ l, q (z.x l)) ∧ (∀ a, q (z.u a) ∧ q (z.v a)) ∧ ∀ j :
    Fin (s + 1),
  q ((P.fldE z j).submatrix finSumFinEquiv.symm id).det ∧ ∀ f i, q (z.b j f (i, i))
/-- 要求z.x等条件同时成立。 -/
def EvalEqShapeCond (q : R → Prop) : Prop := (∀ l, q (z.x l) ∧ ∀ k, q (z.ν l k)) ∧
    (∀ a, q (z.u a) ∧ q (z.v a)) ∧
  ∀ j f i, q (P.evalE2 z j f i)
/-- 要求和式至少为一。 -/
def NumHt (W T θ g : ℕ) : Prop := 1 ≤ P.j₁ ∧ P.j₁ ≤ s ∧ r * T + 3 ≤ θ + P.y s ∧
    (∀ f, (P.shape f).ShiftCond W) ∧
  (∀ j, P.G j ≤ g ∧ ∀ k, P.σ j k ≤ g) ∧
  (∀ k : Fin (s + r), P.j₁ ≤ k → (k : ℕ) < s → T * ∑ i,
      P.σ (k + 1) i + Finset.univ.sup (P.σ (k + 1)) +
    P.y (k + 1) * P.σ (k + 1) k ≤ P.G (k + 1) + P.y k * P.σ (k + 1) k) ∧
  ∃ a, (∀ k : Fin (s + r), (k : ℕ) < P.j₁ → a ≤ P.σ P.j₁ k) ∧
    T * ∑ i, P.σ P.j₁ i + Finset.univ.sup (P.σ P.j₁) + (P.y P.j₁ + 3) * a ≤ P.G P.j₁ + T * a
end ShapeKind
/-- 以求和定义evalEqZero_4。 -/
def evalEqZero_4 {s r : ℕ} {φ R : Type} [CommRing R] (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) R)
    (z : IterateClass s r φ R)
    (i : Fin r × Option (Fin s)) : R :=
  i.2.elim (eval z.x (ρ i.1)) fun a => ∑ l, eval z.x (pderiv l (ρ i.1)) * (z.x l * z.ν l a)
/-- 要求所需的e存在。 -/
def LenCond (G : ℕ → ℕ → ℕ) : Prop := ∀ m D : ℕ, ∃ e ≤ G m (D + 1),
    ∀ (s r W T θ B t g : ℕ) (φ : Type) (P : ShapeKind s r φ),
  P.NumHt W T θ g → D + 1 ≤ T → 2 * (s + r) ^ 2 * (D + 1) < B →
      m + s + r + W + T + B + t + G m (D + 1) ≤ g →
  ∃ len ≤ 10 * (m + 1) * ((s + r + 1) * (D + 2)) ^ 3, ∃ evalEqZero_3 : ℕ → Option (Fin (s + 1)),
    (∀ a j, evalEqZero_3 a = some j → P.j₁ ≤ j.val) ∧ ∀ (p : ℕ) [Fact p.Prime], g < p →
    ∀ (K S η : Type) [Field K] [CharP K p] [Infinite K] [Field S] [Algebra K S]
      (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K))
      (Q : MatCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
      (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S), (∀ i, (ρ i).totalDegree ≤ g) →
      SupportNatAbsCond p m K ρ D W θ Q → AevalEqMatrixDependent_2 p m ρ θ g Q → FilterAevalEqCond_2 p m B (T - 1) Q →
          P.SignVec z D W T e t →
      P.FieldEqSubmatrixCond z (FilterAevalEqCond p m K w g) → FilterAevalEqCond p m K w g (mvPolyWittVector p K z.x (matrixDependent ρ)) →
      P.EvalEqShapeCond z (OfEquivEquivCond p K (m + 1) w g) → ∀ k ≥ (g + 2) ^ 100, SubmodLenCond (submodAux_17 p K (m + 1) w k)
        (submodAux_57 p K (m + 1) k (evalEqZero_4 (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z))
        (fun a f => Submodule.span K {(z.β (evalEqZero_3 a) f).coeff 0 ^ p ^ m} * submodAux_17 p K (m + 1)
            (P.evalE2 z (evalEqZero_3 a) f) k) len
/-- 要求所需的ι存在。 -/
def CardCond_65 : Prop := ∀ (s r D W T θ e t g : ℕ) (φ : Type) [Fintype φ] (P : ShapeKind s r φ)
    (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r),
  P.NumHt W T θ g → 𝓛.CardAbs g → s + r + D + W + T + e + t + card φ ≤ g →
  ∃ (ι : Type) (_ : Fintype ι) (𝒜 : MvPLenD 𝓛.γ ι (LeadCarrier s r) φ (Option (Fin (s + 1)))
      (Fin r × Option (Fin s))),
    card ι ≤ (card φ + 1) * (s + r + 2) ^ 3 ∧ 𝒜.CardAbs ((g + 2) ^ 20) ∧
    (∀ (R : Type) [CommRing R] (c : 𝓛.γ → R) (x : ι → R) (E : R), derivationAux_2 c x 𝒜.D * E = 1 →
      let q := fun a : R => ∃ A : MvPolynomial (𝓛.γ ⊕ ι) ℤ, A.totalDegree ≤ (g + 2) ^ 20 ∧ a =
          E * derivationAux_2 c x A
      let q' := fun a : R => q a ∧ ∃ a', a * a' = 1 ∧ q a'
      ∃ z : IterateClass s r φ R, P.SignVec z D W T e t ∧ P.FieldEqSubmatrixCond z q' ∧
          q' (eval z.x (matrixDependent fun i => subst c (𝓛.ρ i))) ∧
        P.EvalEqShapeCond z q ∧ (∀ j f, z.β j f = E * derivationAux_2 c x (𝒜.β j f) ∧ ∀ i, P.evalE2 z j f i =
            E * derivationAux_2 c x (𝒜.z j f i)) ∧
        ∀ i, evalEqZero_4 (fun i => subst c (𝓛.ρ i)) z i = derivationAux_2 c x (𝒜.ρ i)) ∧
    ∀ (F : Type) [Field F] (c : 𝓛.γ → F) (z : IterateClass s r φ F) (q : F → Prop), P.SignVec z D W T e t →
        P.FieldEqSubmatrixCond z (· ≠ 0) →
      eval z.x (matrixDependent fun i => subst c (𝓛.ρ i)) ≠ 0 → P.EvalEqShapeCond z q → ∃ x : ι → F,
          (∀ l, q (x l)) ∧
        derivationAux_2 c x 𝒜.D ≠ 0 ∧ (∀ j f, derivationAux_2 c x (𝒜.β j f) / derivationAux_2 c x 𝒜.D = z.β j f ∧
          ∀ i, derivationAux_2 c x (𝒜.z j f i) / derivationAux_2 c x 𝒜.D = P.evalE2 z j f i) ∧
        ∀ i, derivationAux_2 c x (𝒜.ρ i) = evalEqZero_4 (fun i => subst c (𝓛.ρ i)) z i
/-- 要求所需的u存在。 -/
def NumFieldCardCond_31 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [Nonempty ι]
    (K D W : ℕ) (x : ι → F) (J : ℝ),
  card ι ≤ K → D ≤ W → 0 < W → (∀ l, x l ≠ 0) →
      (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * cfAux_2 F ≤ J →
  ∑ l, ht (x l) ≤ K * J → ∃ (u : Bool → F) (infPlace : InfinitePlace F → DepTauDep ι)
      (κ₁ : FinitePlace F → DepTauDep ι)
    (S : Finset (FinitePlace F)), (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
    (∀ w, (infPlace w).ShiftCond W ∧ (infPlace w).real = true ∧ (infPlace w).kind = 2 ∧ w (u true) ≤ 1 ∧
      ∀ l, w (x l * u true ^ (-(infPlace w).e l)) ≤ 1 ∧ w (u true ^ ((infPlace w).e l + 1) / x l) ≤ 1) ∧
    (∀ w, (κ₁ w).ShiftCond W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧ w (u false) ≤ 1 ∧
      (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
        w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
      ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
    -(∑ w : InfinitePlace F, w.mult * (infPlace w).valuationEqOne_2 D W * Real.log (w (u true)) +
      ∑ w ∈ S, (κ₁ w).valuationEqOne_2 D W * Real.log (w (u false))) ≤
      (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) + finrank ℚ F *
          (10 * (K + 1) ^ 2 * J)
/-- 要求所需的C存在。 -/
def NumFieldMatrixCond_28 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] (s : ℕ)
    (V : Matrix ι (Fin s) F)
  (Φ : FinitePlace F → Matrix ι ι F) (S : Finset (FinitePlace F)), Function.Injective V.mulVec →
  (∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1)) →
  ∃ (C : Matrix (Fin s) (Fin s) F) (L : Fin s → ℝ), C.det ≠ 0 ∧ Monotone L ∧
    (∀ l k, (∀ w : FinitePlace F, w ((Φ w * (V * C)) l k) ≤ 1) ∧ ∀ w : InfinitePlace F,
        w ((V * C) l k) ≤ Real.exp (L k)) ∧
    (∀ k, L k ≤ ∑ l, ∑ a, ht (V l a) + 2 * cfAux_2 F) ∧
    ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
        (o' : InfinitePlace F → ℝ),
      (∀ w ∈ T, ∀ τ, w (lead (Φ w * (V * C)) τ j) ≤ Real.exp (o w)) →
      (∀ (w : InfinitePlace F) τ, w (lead (V * C) τ j) ≤ Real.exp (o' w)) →
      finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤ ∑ w ∈ T, o w + ∑ w : InfinitePlace F,
          w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * cfAux_2 F)
/-- 要求所需的Y存在。 -/
def MatrixLeadCond : Prop := ∀ (L ι : Type) [Field L] (n : ℕ) (M : Matrix ι (Fin n) L)
    (τ : Fin n ≃ ι),
  (∀ i, lead M τ i ≠ 0) → ∃ (Y : Matrix ι (Fin n) L) (B : Matrix (Fin n) (Fin n) L), M = Y * B ∧
    (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, QuotOfSize ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, QuotOfSize ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue L ℝ, (∀ i l, w (One.adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧ ∀ τ' j, w (lead M τ' j) ≤
          c * w (lead M τ j)
/-- 要求所需的a存在。 -/
def MatrixVecMulCond_2 {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] (x : ι → F)
    (V : Matrix σ ι F) (X : ℝ) : Prop :=
  ∃ a : σ → F, a ≠ 0 ∧ (∀ w, IdealAbsNormCond w x (Matrix.vecMul a V)) ∧
    ∀ (w : InfinitePlace F) l, w (Matrix.vecMul a V l / x l) ≤ Real.exp X
/-- 要求所需的φ存在。 -/
def NumFieldFactorialCond_3 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
    (K k s r D W T θ y g : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r)
  (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W →
      (K + 1) ^ K ≤ W →
  r * T + 3 ≤ θ + y → 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T →
      W ≤ g → 𝓛.CardAbs g →
  RelativeTangentData 𝓛 c x V A → G g * (height c + cfAux_2 F) ≤ J → ∑ l, ht (x l) ≤ K * J →
      ¬ MatrixVecMulCond_2 x V (J / k) →
  ∃ (φ : Type) (_ : Fintype φ) (P : ShapeKind s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧
      P.NumHt W T θ (G g) ∧ ∀ e : ℕ,
    ∃ (z : IterateClass s r φ F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), z.x = x ∧
        P.SignVec z D W T e (G g) ∧
      P.FieldEqSubmatrixCond z (· ≠ 0) ∧ P.EvalEqShapeCond z (ht · ≤ G g * J) ∧
          (∀ i, evalEqZero_4 (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.evalE2 z j (a w) i) ≤ 1) ∧
          (∀ j (w : FinitePlace F) i, w (P.evalE2 z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) → finrank ℚ F * J ≤
          infinitePlaceMult_2 (z.β j) a b
/-- 用幂运算定义factorialAux_16。 -/
def factorialAux_16 (K k L s : ℕ) : ℕ := 10 ^ 25 * k * (K + 1) ^ 7 * (2 ^ s * (s + 2).factorial) * (L + 1)
/-- 要求MatrixVecMulCond_2。 -/
def NumFieldRelativeInequalityAt_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k L s r : ℕ)
    (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) (c : 𝓛.γ → F)
  (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → k ≤ 2 ^ L → 0 < s → 0 < r → s + r ≤ K →
      𝓛.CardAbs (2 ^ 2 ^ L) → RelativeTangentData 𝓛 c x V A →
  (2 ^ 2 ^ factorialAux_16 K k L s : ℕ) * (height c + logFinrank (2 ^ factorialAux_16 K k L s) F) ≤ J → ∑ l,
      ht (x l) ≤ K * J →
  MatrixVecMulCond_2 x V (J / k)
/-- 要求MvPolyAevalCond_2。 -/
def NumFieldFinrankCond_24 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d n L : ℕ) (x₀ : F)
  (𝓛 : IsAlgClosedCharZeroCond_2 (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.CardAbs (2 ^ 2 ^ L) →
  LamAevalCond 𝓛 c (lmulCharpoly k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ intCoeff x₀ →
  let M := factorialAux_16 (factorialAux_3 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) d
  let g := exLogCard d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))
  (2 ^ 2 ^ M : ℕ) * (height c + logFinrank (2 ^ M) k) ≤ ht x₀ →
      MvPolyAevalCond_2 g (g * height c) (lmulCharpoly k d x₀ ∘ 𝓛.e)
/-- 要求LenCond。 -/
def LenCondCardCondCond : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PrimeCharPCond_19 → PrimeCharPCond_20 → PrimeCharPCond_56 → PrimeCharPCond_53 →
    PrimeCharPCond_34 →
  ∀ G, PrP11 G → LenCond G
/-- 要求CardCond_65。 -/
def CardCondLenCondCond_2 : Prop := MvPolyBddDegreeCond → CardCond_65
/-- 要求NumFieldCardCond_31。 -/
def CardCondLenCondCond_5 : Prop := NumFieldFinitePlaceCond_2 → NumFieldInfinitePlaceCond_13 → NumFieldCardCond_31
/-- 要求该结论。 -/
def CardCondLenCondCond_4 : Prop := NumFieldAbcStatementCond → NumFieldMatrixCond_28
/-- 要求exLogCard。 -/
def CardCondLenCondCond : Prop := MonotoneCondCond → MvPolyBddDegreeCond → NumFieldAbcStatementCond → NumFieldQuotOfSizeCond (exLogCard 0 1) →
    AbsValMatrixCond → NumFieldCardCond_31 →
  NumFieldMatrixCond_28 → MatrixLeadCond → NumFieldFactorialCond_3 (exLogCard 0 2)
/-- 要求该结论。 -/
def CardCondLenCondCond_3 : Prop := NumFieldLogFinrankCond → MonotoneCondCond → UniformlyEncardCond.PrimeCharPCond_2 → ChartVanishingPolynomial →
    (LenCond fun m d => exLogCard (m + 2) 2 d) →
  CardCond_65 → NumFieldFactorialCond_3 (exLogCard 0 2) → (LenCardCond fun y => (y + 2) ^ 10 ^ 20) → NumFieldRelativeInequalityAt_4
/-- 要求该结论。 -/
def AbcRelativeFixedDegreeCond_2 : Prop := NumFieldLogFinrankCond → MonotoneCondCond → ArithRelativeFormCond_2 →
    (∀ d, NumFieldMatrixCond_15 d (exLogCard d 3)) → NumFieldMatrixCond_6 →
  NumFieldFinrankCond_26 → SymbolBound → NumFieldRelativeInequalityAt_4 → NumFieldFinrankCond_24
/-- 要求该结论。 -/
def AbcRelativeFixedDegreeCond : Prop := NumFieldLogFinrankCond → MonotoneCondCond → NumFieldCardCond_2 → (∀ d, NumFieldHeightCond_2 d (exLogCard d 3)) →
    NumFieldFinrankCond_26 →
  NumFieldFinrankCond_24 → AbcRelativeFixedDegree
end Arithmetic.FixedDegree
end
end

/- P.M72512 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
/-- 由carrier构造submodMvPoly_8。 -/
def submodMvPoly_8 {K S σ : Type} [Field K] [CommRing S] [Algebra K S] (𝔅 : Submodule K S) :
    Submodule K (MvPolynomial σ S) :=
  { carrier := {f | ∀ b, f.coeff b ∈ 𝔅}
  , add_mem' ha hb b := by simpa using 𝔅.add_mem (ha b) (hb b)
    zero_mem' b := by simp
    smul_mem' a f hf b := by simpa using 𝔅.smul_mem a (hf b) }
/-- 逐点定义matrixWittVector_5。 -/
def matrixWittVector_5 (S ι κ : Type) [CommRing S] :
    Matrix ι κ (WittVector p (psIdl S fun _ : ι × κ => m + 1)) :=
  fun l k => aevalId p (fun _ : ι × κ => m + 1) S (l, k)
/-- 按条件分段定义matrixWittVector_6。 -/
def matrixWittVector_6 {R ι κ : Type} [CommRing R] [DecidableEq κ] (a : ι → ℕ) (k : κ)
    (ν : Matrix ι κ (WittVector p R)) : Matrix ι κ (WittVector p (psIdl R fun _ : ι => m + 1)) :=
  fun l k' => if k' = k then (a l : WittVector p _) + aevalId p (fun _ : ι => m + 1) R l
    else WittVector.map C (ν l k')
end Defs
/-- 要求所需的G存在。 -/
def PrimeCharPCond_59 : Prop := PrimeCharPCond_19 → ∀ (p : ℕ) [Fact p.Prime] (m Γ θ d : ℕ)
  (K S ι κ : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι] [Fintype κ]
  [DecidableEq κ] (Q : MatCoeffCarrier K (m + 1) ι) (x : Pt p ι S) (𝔅 : Submodule K S)
  (I : ProjH fun _ : κ => m + 1) (k : κ), 2 * m ≤ Γ → Q ∈ smDep p _ K 1 d → SmH p m Γ θ x Q 𝔅 →
  index p m Γ I < (θ + 1) * p ^ m →
    ∃ G : psIdl (psIdl S fun _ : ι × κ => m + 1) fun _ : ι => m + 1,
      (∀ ν : Matrix ι κ (WittVector p S), (filter3 p m x ν Q).coeff I =
        ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom)) ∧
      (∀ a : ι → ℕ, ev (psIdl S fun _ : ι × κ => m + 1) _
          (fun l => (a l : WittVector p (psIdl (psIdl S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)) +
            aevalId p _ _ l) G =
        (filter3 p m (Pt.map C (Pt.map C x)) (matrixWittVector_6 p m a k (matrixWittVector_5 p m S ι κ)) Q).coeff
          I) ∧
      (∀ γ, G.coeff γ ∉ submodMvPoly_8 𝔅 →
        2 * Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
          Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) ∧
      ∀ γ b, (G.coeff γ).coeff b ≠ 0 → idlEqP p 1 γ + idlEqP p 1 b ≤ d
/-- 要求幂的上界。 -/
def PrimeCharPCond_43 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m B T : ℕ) (K R ι κ : Type) [Field K]
  [CharP K p] [CommRing R] [Algebra K R] [Fintype ι] [Fintype κ] [DecidableEq κ]
  (Q : MatCoeffCarrier K (m + 1) ι) (x : Pt p ι R) (ν : Matrix ι κ (WittVector p R)) (a : ι → ℕ) (k : κ)
  (I : ProjH fun _ : κ => m + 1), (∀ l, 1 ≤ a l ∧ a l ≤ B) → FilterAevalEqCond_2 p m B T Q →
  (T + 1) * p ^ m ≤ domDeg p I k →
    ∀ c ∈ ((filter3 p m (Pt.map C x) (matrixWittVector_6 p m a k ν) Q).coeff I).support,
      p ^ m ≤ Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => p ^ v.1.2) c
/-- 要求两项为零。 -/
def PrimeCharPCond_62 : Prop := MvPolyTotalDegreeCond_15 → ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ) (K ι : Type) [Field K]
  [CharP K p] [Fintype ι] (f : psIdl K fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ b ∈ f.support,
    2 * Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) b < p ^ m ∧
      Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) →
    ∀ c ∈ (ev K _ (fun l => (a l : WittVector p (psIdl K fun _ : ι => m + 1)) + aevalId p _ K l) f).support,
      p ^ m ≤ Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => p ^ v.1.2) c) →
  f = 0
/-- 要求属于给定集合。 -/
def PrimeCharPCond_65 : Prop := PrimeCharPCond_62 → MvPolyTotalDegreeCond_15 → ∀ (p : ℕ) [Fact p.Prime] (m B d : ℕ)
  (K A ι : Type) [Field K] [CharP K p] [CommRing A] [Algebra K A] [Fintype ι] (Z : Submodule K A)
  (G : psIdl A fun _ : ι => m + 1), B < p → 2 * card ι * d < B →
  (∀ γ, G.coeff γ ∉ Z →
    2 * Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) γ < p ^ m ∧
      Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => p ^ v.1.2) γ ≤ d * p ^ m) →
  (∀ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) → ∀ c,
    (ev A _ (fun l => (a l : WittVector p (psIdl A fun _ : ι => m + 1)) + aevalId p _ A l) G).coeff c ∉ Z →
      p ^ m ≤ Finsupp.weight (fun v : inrE fun _ : ι => m + 1 => p ^ v.1.2) c) →
  ∀ γ, G.coeff γ ∈ Z
/-- 要求属于submodAux_17。 -/
def PrimeCharPCond_60 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ)
  (K S ι κ η : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (ν : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S) (k : κ)
  (G : psIdl (psIdl S fun _ : ι × κ => m + 1) fun _ : ι => m + 1), (∀ l a, OfEquivEquivCond p K (m + 1) w c (ν l a)) →
  (∀ γ, G.coeff γ ∈ submodMvPoly_8 𝔅) → (∀ γ b, (G.coeff γ).coeff b ≠ 0 → idlEqP p 1 γ + idlEqP p 1 b ≤ d) →
    ev S _ (fun l => ν l k) (G.map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom) ∈
      𝔅 * submodAux_17 p K (m + 1) w (c * d : ℕ)
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector maxIdealId)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]
/-- 逐点定义mvPolyWittVector_8。 -/
def mvPolyWittVector_8 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
  Sum.elim (fun s => X (Sum.inl s)) fun i =>
    aeval (fun l => C (x l) + X l) (MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)) -
      C (mvPolyWittVector p K x (ρ i))
/-- 要求系数恒等式。 -/
def CoeffDegreeCond (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (d T : ℕ)
    (h g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) : Prop :=
  ∀ l, (g l).coeff 0 = 0 ∧ (∀ a, OfEquivEquivCond p K (m + 1) w (d * a.degree : ℕ) ((g l).coeff a)) ∧
    (∀ a ∈ (aeval g (h l) - X l).support, T < a.degree) ∧ ∀ a ∈ (aeval h (g l) - X l).support,
        T < a.degree
/-- 逐点定义wittVectorEval_3。 -/
def wittVectorEval_3 (x : Pt p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
    (Q : MatCoeffCarrier K (m + 1) (σ ⊕ ν)) : psIdl S fun _ : σ ⊕ ν => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (aevalId p (fun _ : σ ⊕ ν => m + 1) S) (g l)) Q
end Defs
/-- 要求所需的g存在。 -/
def PrimeCharPCond_99 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c k T : ℕ) (K S σ ν η : Type) [Field K]
    [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S) (w : η → WittVector p S),
  card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → (∀ l, OfEquivEquivCond p K (m + 1) w c (x l)) →
  FilterAevalEqCond p m K w c (mvPolyWittVector p K x (matrixDependent ρ)) →
    ∃ g, CoeffDegreeCond p m K w ((c + k + 2) ^ 4) T (mvPolyWittVector_8 p ρ x) g
/-- 要求属于submodAux_17。 -/
def PrimeCharPCond_108 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ ν)) (x : Pt p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : ProjH fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k →
      Q ∈ smDep p _ K 1 k →
  (∀ l, OfEquivEquivCond p K (m + 1) w c (x l)) → CoeffDegreeCond p m K w ((c + k + 2) ^ 4) T
      (mvPolyWittVector_8 p ρ x) g →
  SmH p m Γ θ x Q 𝔅 → index p m Γ I < θ * p ^ m →
    (wittVectorEval_3 p m x g Q).coeff I ∈ 𝔅 * submodAux_17 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)
/-- 要求属于submodAux_57。 -/
def PrimeCharPCond_105 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ t c k T : ℕ) (K S σ ν η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ ν)) (x : Pt p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (I : ProjH fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m →
  (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ smDep p _ K 1 k → AevalEqMatrixDependent_2 p m ρ t k Q →
  (∀ l, OfEquivEquivCond p K (m + 1) w c (x l)) → FilterAevalEqCond p m K w c (mvPolyWittVector p K x (matrixDependent ρ)) →
  CoeffDegreeCond p m K w ((c + k + 2) ^ 4) T (mvPolyWittVector_8 p ρ x) g → index p m Γ I ≤ T →
  ∑ i, domDeg p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (wittVectorEval_3 p m x g Q).coeff I ∈
      submodAux_57 p K (m + 1) k (fun i : ν => mvPolyWittVector p K x (ρ i)) * submodAux_17 p K (m + 1) w
          ((c + k + 2) ^ 6 : ℕ)
/-- 要求属于submodAux_57。 -/
def PrimeCharPCond_80 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
      [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ ν)) (x : Pt p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (A : Finset κ)
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : ProjH fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → t ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
      Q ∈ smDep p _ K 1 k →
  (∀ l, OfEquivEquivCond p K (m + 1) w c (x l) ∧ ∀ a, OfEquivEquivCond p K (m + 1) w c (v l a)) →
  CoeffDegreeCond p m K w ((c + k + 2) ^ 4) ((θ + k + 1) * p ^ m) (mvPolyWittVector_8 p ρ x) g →
  (∀ I' : ProjH fun _ : σ ⊕ ν => m + 1, index p m Γ I' < θ * p ^ m →
    (wittVectorEval_3 p m x g Q).coeff I' ∈ 𝔅 * submodAux_17 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  (∀ I' : ProjH fun _ : σ ⊕ ν => m + 1, index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    ∑ i, domDeg p I' (Sum.inr i) + p ^ m ≤ t * p ^ m → (wittVectorEval_3 p m x g Q).coeff I' ∈
      submodAux_57 p K (m + 1) k (fun i : ν => mvPolyWittVector p K x (ρ i)) * submodAux_17 p K (m + 1) w
          ((c + k + 2) ^ 6 : ℕ)) →
  index p m Γ I < (θ + 1) * p ^ m → ∑ a ∈ Aᶜ, domDeg p I a + 3 * p ^ m ≤ t * p ^ m →
      (filter3 p m x v Q).coeff I ∈
    (𝔅 ⊔ submodAux_57 p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (mvPolyWittVector p K x (ρ i.1)) fun a => ∑ l, mvPolyWittVector p K x (pderiv l (ρ i.1)) * v l a) *
      submodAux_17 p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)
/-- 要求两项为零。 -/
def PrimeCharPCond_73 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ ν)) (x : Pt p (σ ⊕ ν) S),
  k < t → AevalEqMatrixDependent_2 p m ρ t k Q → IsUnit (mvPolyWittVector p K x (matrixDependent ρ)) → Q = 0
/-- 要求PrimeCharPCond_99。 -/
def ArithFixedDegreeCond_39 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → AddSubgroupMvPolyCond → PrimeCharPCond_99
/-- 要求PrimeCharPCond_108。 -/
def ArithFixedDegreeCond_42 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCond_108
/-- 要求PrimeCharPCond_105。 -/
def ArithFixedDegreeCond_34 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCond_105
/-- 要求PrimeCharPCond_80。 -/
def ArithFixedDegreeCond_51 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCond_19 → PrimeCharPCond_80
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ]
/-- 以求和定义wittVectorAevalEq_5。 -/
def wittVectorAevalEq_5 (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : Pt p (σ ⊕ ν) (psIdl S fun _ : κ => m + 1) :=
  fun l => ∑ a, WittVector.map C (v l a) * aevalId p (fun _ : κ => m + 1) S a
/-- 逐点定义evalWittVector_3。 -/
def evalWittVector_3 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : Pt p (σ ⊕ ν) (psIdl S fun _ : κ => m + 1) :=
  fun l => eval₂ (WittVector.map C) (wittVectorAevalEq_5 p m v) (mvPolyWittVector_8 p ρ x l)
/-- 以求和定义pderivAux。 -/
def pderivAux (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) : Pt p (ν × A) S :=
  fun i => ∑ l, mvPolyWittVector p K x (pderiv l (ρ i.1)) * v l i.2
/-- 逐点定义submodAux_201。 -/
def submodAux_201 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (U : ℕ) : Submodule K S :=
  Submodule.map (ev K (fun _ : ν × A => m + 1) (pderivAux p ρ x v A)).toLinearMap
    (smDep3 p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m) ⊓
      smDep p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m))
end Defs
/-- 要求属于submodAux_17。 -/
def PrimeCharPCond_161 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ ν))
  (x : Pt p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
  (w : η → WittVector p S) (I' : ProjH fun _ : σ ⊕ ν => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ smDep p _ K 1 k →
  (∀ l, OfEquivEquivCond p K (m + 1) w c (x l)) →
  CoeffDegreeCond p m K w ((c + k + 2) ^ 4) T (mvPolyWittVector_8 p ρ x) g →
  index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    (wittVectorEval_3 p m x g Q).coeff I' ∈ submodAux_17 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)
/-- 要求系数恒等式。 -/
def PrimeCharPCond_172 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ k d : ℕ) (K S σ ν κ η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Fintype κ] [DecidableEq κ] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (Q : MatCoeffCarrier K (m + 1) (σ ⊕ ν)) (x : Pt p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (w : η → WittVector p S) (I : ProjH fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ smDep p _ K 1 k → CoeffDegreeCond p m K w d ((θ + k + 1) * p ^ m) (mvPolyWittVector_8 p ρ x) g →
  index p m Γ I < (θ + 1) * p ^ m →
    (filter3 p m x v Q).coeff I =
      (ev S (fun _ : σ ⊕ ν => m + 1) (evalWittVector_3 p m ρ x v)
        (wittVectorEval_3 p m x g Q)).coeff I
/-- 要求属于index。 -/
def PrimeCharPCond_156 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k : ℕ)
  (K S σ ν κ η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (I' : ProjH fun _ : σ ⊕ ν => m + 1) (I : ProjH fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, OfEquivEquivCond p K (m + 1) w c (x l) ∧ ∀ a, OfEquivEquivCond p K (m + 1) w c (v l a)) →
  index p m Γ I < (θ + 1) * p ^ m →
    (ev S (fun _ : σ ⊕ ν => m + 1) (evalWittVector_3 p m ρ x v) (monomial I' 1)).coeff I ∈
      ⨆ (U : ℕ) (_ : index p m Γ I' + ∑ i, domDeg p I' (Sum.inr i) ≤
          index p m Γ I + ∑ a ∈ Aᶜ, domDeg p I a + U ∧ U ≤ ∑ a ∈ A, domDeg p I a),
        submodAux_201 p m ρ x v A U * submodAux_17 p K (m + 1) w ((c + k + 2) ^ 4 : ℕ)
/-- 要求PrimeCharPCond_161。 -/
def ArithFixedDegreeCond_29 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCond_161
/-- 要求PrimeCharPCond_172。 -/
def ArithFixedDegreeCond_41 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCond_172
/-- 要求PrimeCharPCond_156。 -/
def ArithFixedDegreeCond_32 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCond_156
/-- 要求PrimeCharPCond_80。 -/
def ArithFixedDegreeCond_30 : Prop :=
  UniformlyEncardCond.PrimeCharPCond_2 → PrimeCharPCond_161 → PrimeCharPCond_172 → PrimeCharPCond_156 →
    PrimeCharPCond_80
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]
/-- 以求和定义wittVector_24。 -/
def wittVector_24 {A : Type} [CommRing A] (h : WittVector p A) (e : ℤ) (n : ℕ) : WittVector p A :=
  (1 + h) ^ e.toNat * (∑ i ∈ Finset.range n, (-h) ^ i) ^ (-e).toNat
/-- 逐点定义wittVectorWittVector。 -/
def wittVectorWittVector (x : Pt p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) :
    Pt p ι (psIdl S fun _ : Option ι => m + 1) := fun l =>
  WittVector.map C (x l) *
    wittVector_24 p ((δ : WittVector p _) * WittVector.map C u₁ *
      aevalId p (fun _ : Option ι => m + 1) S none) (e l) n *
    (1 + aevalId p (fun _ : Option ι => m + 1) S (some l))
/-- 由ev构造该量。 -/
def arithmeticFixedDegree_2 {K : Type} [Field K] [Algebra K S] (Q : MatCoeffCarrier K (m + 1) ι) (x : Pt p ι S)
    (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) : psIdl S fun _ : Option ι => m + 1 :=
  ev K _ (wittVectorWittVector p m x u₁ e δ n) Q
/-- 要求乘积的上界。 -/
def CardNatAbsCond_3 {K κ η : Type} [Field K] [Algebra K S] [Fintype ι]
    (Γ θ D k c ε N δ : ℕ) (Q : MatCoeffCarrier K (m + 1) ι) (e : ι → ℤ) (x u' t : Pt p ι S) (u : WittVector p S)
    (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S)) (w : η → WittVector p S) :
    Prop :=
  2 * m + 2 ≤ Γ ∧ m + θ + D + N + ε + card ι + ∑ l, (e l).natAbs ≤ k ∧ Q ∈ smDep p _ K 1 k ∧
    SubmodDepWittVectorCond p m K Q D k e ε N ∧ (δ = 1 ∧ ε = 0 ∨ δ = 0 ∧ ∀ a, y (none, a) = 0) ∧
    (∀ l, t l * u' l = u ^ ε) ∧ (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) ∧
    (∀ l a, u * v l a = x l * (u * y (some l, a) + e l * y (none, a))) ∧ FilterAevalEqCond p m K w c u ∧
    (∀ l, FilterAevalEqCond p m K w c (x l)) ∧ ∀ i, OfEquivEquivCond p K (m + 1) w c (y i)
end Defs
/-- 要求所需的M存在。 -/
def PrimeCharPCond_86 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ)
    (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : MatCoeffCarrier K (m + 1) ι) (e : ι → ℤ)
      (x u' t : Pt p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S),
  CardNatAbsCond_3 p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  ∃ M : (ProjH fun _ : Option ι => m + 1) → (ProjH fun _ : κ => m + 1) → S,
    (∀ I, index p m Γ I < (θ + 1) * p ^ m → (filter3 p m x v Q).coeff I =
      ∑ J ∈ (arithmeticFixedDegree_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).support,
          (arithmeticFixedDegree_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) ∧
    (∀ J I, M J I ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧
    (∀ J I, ∀ a ≤ k + 1, u.coeff 0 ^ (a * p ^ m) * M J I ∈ submodAux_17 p K (m + 1) w
        ((c + k + 2) ^ 5 : ℕ)) ∧
    ∀ J I, index p m Γ I < index p m Γ J + p ^ m → u.coeff 0 ^ (δ * p ^ m) * M J I ∈
      submodAux_17 p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
          ((k + 2) ^ 5 : ℕ)
/-- 要求属于submodAux_17。 -/
def PrimeCharPCond_96 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : MatCoeffCarrier K (m + 1) ι) (e : ι → ℤ)
      (x u' t : Pt p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  CardNatAbsCond_3 p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 → SmH p m Γ θ x Q 𝔅 →
    ∀ J, index p m Γ J < θ * p ^ m → (arithmeticFixedDegree_2 p m Q x u₁ e δ
        ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * submodAux_17 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)
/-- 要求属于Submodule.span。 -/
def PrimeCharPCond_102 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : MatCoeffCarrier K (m + 1) ι) (e : ι → ℤ)
      (x u' t : Pt p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  CardNatAbsCond_3 p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  (∀ J, index p m Γ J < θ * p ^ m → (arithmeticFixedDegree_2 p m Q x u₁ e δ
      ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * submodAux_17 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) →
    ∀ J, index p m Γ J < (θ + 1) * p ^ m → u.coeff 0 ^ (N * p ^ m) *
        (arithmeticFixedDegree_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈
      Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} * submodAux_17 p K (m + 1)
          (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y)
              ((k + 2) ^ 5 : ℕ) ⊔ 𝔅 * submodAux_17 p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)
/-- 要求PrimeCharPCond_86。 -/
def ArithFixedDegreeCond_52 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCond_19 →
    PrimeCharPCond_86
/-- 要求PrimeCharPCond_96。 -/
def ArithFixedDegreeCond_46 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCond_96
/-- 要求PrimeCharPCond_102。 -/
def ArithFixedDegreeCond_40 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCond_102
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]
/-- 按条件分段定义matrixWittVector_4。 -/
def matrixWittVector_4 [DecidableEq ι] (x : Pt p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ : ℕ) :
    Matrix ι (Option ι) (WittVector p S) :=
  fun l o => o.elim ((δ : WittVector p S) * u₁ * (e l : WittVector p S) * x l) fun l' => if l =
      l' then x l else 0
/-- 逐点定义aevalEqWittVector。 -/
def aevalEqWittVector (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) :
    Pt p (Option ι) (psIdl S fun _ : Option ι => m + 1) :=
  let Y := aevalId p (fun _ : Option ι => m + 1) S
  let h := (δ : WittVector p _) * WittVector.map C u₁ * Y none
  fun o => o.elim (Y none) fun l => (1 + Y (some l) + (e l : WittVector p _) * h) * wittVector_24 p
      h (-e l) n - 1
end Defs
/-- 要求系数恒等式。 -/
def PrimeCharPCond_190 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [DecidableEq ι] (Q : MatCoeffCarrier K (m + 1) ι) (e : ι → ℤ) (x : Pt p ι S)
      (u₁ : WittVector p S)
  (I : ProjH fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → index p m Γ I < n →
    (filter3 p m x (matrixWittVector_4 p x u₁ e δ) Q).coeff I =
        ∑ J ∈ (arithmeticFixedDegree_2 p m Q x u₁ e δ n).support,
      (arithmeticFixedDegree_2 p m Q x u₁ e δ n).coeff J *
          (ev K _ (aevalEqWittVector p m u₁ e δ n) (monomial J 1)).coeff I
/-- 要求属于submodAux_17。 -/
def PrimeCharPCond_164 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S : Type) [Field K] [CharP K p]
    [CommRing S] [Algebra K S]
  (u u₁ : WittVector p S), u * u₁ = 1 → ∀ j ≤ m, u.coeff 0 ^ ((2 * j + 1) * p ^ j) * u₁.coeff j ∈
    submodAux_17 p K (m + 1) (fun _ : Unit => u) (((2 * j + 1) * p ^ j : ℕ) / p ^ m)
/-- 要求ev等条件同时成立。 -/
def PrimeCharPCond_160 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] (e : ι → ℤ) (u u₁ : WittVector p S) (J I : ProjH fun _ : Option ι => m + 1),
      2 * m + 2 ≤ Γ → δ ≤ 1 → 2 ≤ n →
  u * u₁ = 1 → let M := (ev K _ (aevalEqWittVector p m u₁ e δ n) (monomial J 1)).coeff I
    (M ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧ ∀ a : ℕ, index p m Γ I ≤ index p m Γ J + a →
      u.coeff 0 ^ (δ * a) * M ∈ submodAux_17 p K (m + 1) (fun _ : Unit => u) (a / p ^ m)
/-- 要求PrimeCharPCond_190。 -/
def ArithFixedDegreeCond_47 : Prop := PhaseSurjectiveSurjectivePhaseData → PrimeCharPCond_190
/-- 要求PrimeCharPCond_164。 -/
def ArithFixedDegreeCond_37 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCond_164
/-- 要求PrimeCharPCond_160。 -/
def ArithFixedDegreeCond_27 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCond_164 → PrimeCharPCond_160
/-- 要求PrimeCharPCond_86。 -/
def ArithFixedDegreeCond_43 : Prop :=
  UniformlyEncardCond.PrimeCharPCond_2 → PrimeCharPCond_19 → PrimeCharPCond_190 → PrimeCharPCond_160 → PrimeCharPCond_86
end Arithmetic.FixedDegree
end
end

/- P.M12801 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector maxIdealId)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
/-- 逐点定义wittVectorEval。 -/
def wittVectorEval {S σ ν : Type} [CommRing S] (x : Pt p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) :
    Pt p (σ ⊕ ν) (psIdl S fun _ : σ ⊕ ν => m + 1) :=
  fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (aevalId p (fun _ : σ ⊕ ν => m + 1) S) (g l)
/-- 组合各分量定义idealAux_12。 -/
def idealAux_12 (Γ T : ℕ) (κ S : Type) [CommRing S] : Ideal (psIdl S fun _ : κ => m + 1) :=
  { carrier := {P | ∀ a ∈ P.support, T < index p m Γ a}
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
      exact (hP a' ha').trans_le (by unfold index; rw [map_add]; exact Nat.le_add_left _ _) }
end Defs
/-- 要求属于idealAux_12。 -/
def PrimeCharPCond_154 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (M : MatCoeffCarrier K (m + 1) ν), 2 * m + 2 ≤ Γ →
  CoeffDegreeCond p m K w ((c + k + 2) ^ 4) T (mvPolyWittVector_8 p ρ x) g →
    ev K _ (fun i => mvPolyWittVector p K (wittVectorEval p m x g) (ρ i)) M -
        ev K _ (fun i => WittVector.map C (mvPolyWittVector p K x (ρ i)) +
          aevalId p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M ∈ idealAux_12 p m Γ T (σ ⊕ ν) S
/-- 要求属于submodAux_57。 -/
def PrimeCharPCond_67 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K]
  [CharP K p] [CommRing S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (r : ν → WittVector p S) (M : MatCoeffCarrier K (m + 1) ν) (I : ProjH fun _ : σ ⊕ ν => m + 1),
  M ∈ smDep3 p (fun _ : ν => m + 1) K 1 t ⊓ smDep p (fun _ : ν => m + 1) K 1 k →
  ∑ i, domDeg p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (ev K _ (fun i => WittVector.map C (r i) + aevalId p (fun _ : σ ⊕ ν => m + 1) S (.inr i))
      M).coeff I ∈ submodAux_57 p K (m + 1) k r
/-- 要求属于submodAux_17。 -/
def PrimeCharPCond_187 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (B : MatCoeffCarrier K (m + 1) (σ ⊕ ν)) (I : ProjH fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → (∀ l, OfEquivEquivCond p K (m + 1) w c (x l)) →
  CoeffDegreeCond p m K w ((c + k + 2) ^ 4) T (mvPolyWittVector_8 p ρ x) g → B ∈ smDep p _ K 1 k →
  index p m Γ I ≤ T →
    (ev K _ (wittVectorEval p m x g) B).coeff I ∈ submodAux_17 p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)
/-- 要求所需的V存在。 -/
def PrimeCharPCond_173 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T E : ℕ)
  (K S σ ν η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → E ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, OfEquivEquivCond p K (m + 1) w c (x l)) → FilterAevalEqCond p m K w c (mvPolyWittVector p K x (matrixDependent ρ)) →
  CoeffDegreeCond p m K w ((c + k + 2) ^ 4) T (mvPolyWittVector_8 p ρ x) g →
    ∃ V : psIdl S fun _ : σ ⊕ ν => m + 1,
      (∀ I, index p m Γ I ≤ T →
        V.coeff I ∈ submodAux_17 p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ)) ∧
      V * (mvPolyWittVector p K (wittVectorEval p m x g) (matrixDependent ρ)).coeff 0 ^ (E * p ^ m) - 1 ∈
        idealAux_12 p m Γ T (σ ⊕ ν) S
/-- 要求PrimeCharPCond_154。 -/
def ArithFixedDegreeCond_13 : Prop := PhaseSurjectiveSurjectivePhaseData → PrimeCharPCond_154
/-- 要求PrimeCharPCond_187。 -/
def ArithFixedDegreeCond_17 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCond_187
/-- 要求PrimeCharPCond_173。 -/
def ArithFixedDegreeCond_14 : Prop :=
  UniformlyEncardCond.PrimeCharPCond_2 → PhaseSurjectiveSurjectivePhaseData → PrimeCharPCond_173
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V
open Fintype (card)
/-- 要求幂的上界。 -/
def PrimeSupportCond_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N j T y : ℕ)
  (I : ProjH fun _ : Fin N × Fin N => m + 1), (∀ v ∈ I.support, v.1.1.1 ≤ v.1.1.2) →
  2 * Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I < p ^ m →
  (∀ i, ∑ k, domDeg p I (i, k) ≤ T * p ^ m) → (∀ k, ∑ i, domDeg p I (i, k) ≤ T * p ^ m) →
  (N - j) * T * p ^ m ≤ ∑ i : Fin N with j ≤ i.val, ∑ k, domDeg p I (i, k) + y * p ^ m →
    ∀ i : Fin N, j ≤ i.val → (T - 2 * y - 1) * p ^ m ≤ I ⟨((i, i), 0), Nat.succ_pos m⟩
/-- 要求属于submodAux_17。 -/
def PrimeCharPCond_55 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m σ : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (w : η → WittVector p S) (o o' : η) (a : WittVector p S),
  (w o).coeff 0 ≠ 0 → a * w o ^ σ = w o' → ∀ j ≤ m,
    (w o).coeff 0 ^ (σ * (j + 1) * p ^ j) * a.coeff j ∈
      UniformlyEncardCond.submodAux_17 p K (m + 1) w (((1 + σ * j) * p ^ j : ℕ) / p ^ m : ℝ)
/-- 要求属于submodAux_17。 -/
def PrimeCharPCond_182 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N : ℕ) (K S : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (a b : Fin N × Fin N → WittVector p S) (v : WittVector p S)
      (σ : Fin N → ℕ)
  (J : ProjH fun _ : Fin N × Fin N => m + 1) (E : ℕ), v.coeff 0 ≠ 0 → (∀ q, a q * v ^ σ q.2 = b q) →
  Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J ≤ E →
    v.coeff 0 ^ E * ev K _ a (monomial J 1) ∈ UniformlyEncardCond.submodAux_17 p K (m + 1)
      (fun o : Option (Fin N × Fin N) => o.elim v b)
      ((E + Finsupp.weight (fun q => p ^ q.1.2) J : ℕ) / p ^ m : ℝ)
/-- 要求PrimeCharPCond_182。 -/
def ArithFixedDegreeCond_7 : Prop := PrimeCharPCond_55 → PrimeCharPCond_182
/-- 要求PrimeCharPCond_34。 -/
def ArithFixedDegreeCond_12 : Prop := PrimeSupportCond_3 → PrimeCharPCond_182 → PrimeCharPCond_34
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector maxIdealId)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
/-- 要求SubmodLenCond。 -/
def SubmodLenCond_3 : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S]
    (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, G a ⊆ 𝒪 ∧ ∀ f, G a ⊆ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → SubmodLenCond 𝒪 𝓡 𝓕 len
/-- 要求θ'。 -/
def PrimeCharPCond_54 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K σ ν : Type) [Field K] [CharP K p]
    [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ θ' k k' : ℕ)
      (Q : MatCoeffCarrier K (m + 1) (σ ⊕ ν)),
  θ' ≤ θ → k ≤ k' → AevalEqMatrixDependent_2 p m ρ θ k Q → AevalEqMatrixDependent_2 p m ρ θ' k' Q
/-- 要求filter3恒等式。 -/
def PrimeShiftCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι : Type) [Field K] [CommRing S]
    [Algebra K S]
  [Fintype ι] [DecidableEq ι] (x : Pt p ι S) (Q : MatCoeffCarrier K (m + 1) ι), filter3 p m x 1 Q = shift p m x Q
/-- 要求属于submodAux_17。 -/
def PrimeCharPCond_5 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PrimeCharPCond_19 →
    ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c d : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [CommRing S] [Algebra K S] [Fintype κ] [DecidableEq κ] (Q : MatCoeffCarrier K (m + 1) ι) (x : Pt p ι S)
  (ν : Matrix ι κ (WittVector p S)) (a : Matrix κ κ (WittVector p S)) (A : Finset κ)
  (w : η → WittVector p S)
  (𝔅 : Submodule K S), 2 * m + 2 ≤ Γ → (∀ i k, OfEquivEquivCond p K (m + 1) w c (a i k)) →
  (∀ i k, i ∉ A → k ∈ A → a i k = 0) →
  (∀ I : ProjH fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, domDeg p I i < d →
    (filter3 p m x ν Q).coeff I ∈ 𝔅) →
  ∀ I : ProjH fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, domDeg p I i < d →
    (filter3 p m x (ν * a) Q).coeff I ∈ 𝔅 * submodAux_17 p K (m + 1) w (c * θ : ℕ)
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
/-- 要求SubmodLenCond。 -/
def SubmodLenCond_2 : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S]
    (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, ∀ y ∈ G a, y ∈ 𝒪 ∧ ∀ f, y ∈ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → SubmodLenCond 𝒪 𝓡 𝓕 len
/-- 要求属于smDep。 -/
def PrimeSupportCond_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι]
    [DecidableEq ι]
  (P : MatCoeffCarrier K (m + 1) ι) (d : ℕ), (∀ b ∈ P.support, ∑ l, domDeg p b l ≤ d * p ^ m) → P ∈ smDep p _ K 1 d
/-- 要求idlEqP恒等式。 -/
def PrimeCond_14 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (ι : Type) [Fintype ι]
    [DecidableEq ι]
  (I : ProjH fun _ : ι => m + 1), idlEqP p 1 I = (∑ l, domDeg p I l : ℕ) / (p : ℝ) ^ m
/-- 要求k'。 -/
def PrimeCond_17 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι]
  (Q : MatCoeffCarrier K (m + 1) ι) (D k k' : ℕ) (e : ι → ℤ) (ε N : ℕ), k ≤ k' → SubmodDepWittVectorCond p m K Q D k e ε N →
    SubmodDepWittVectorCond p m K Q D k' e ε N
/-- 要求属于submodAux_17。 -/
def PrimeCharPCond_71 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ) (K S ι κ η : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] [Fintype κ] (x : Pt p ι S) (ν : Matrix ι κ (WittVector p S))
      (w : η → WittVector p S)
  (Q : MatCoeffCarrier K (m + 1) ι) (I : ProjH fun _ : κ => m + 1), Q ∈ smDep p _ K 1 d →
      (∀ l, OfEquivEquivCond p K (m + 1) w c (x l)) →
  (∀ l k, OfEquivEquivCond p K (m + 1) w c (ν l k)) →
      (filter3 p m x ν Q).coeff I ∈ submodAux_17 p K (m + 1) w (c * d : ℕ)
/-- 要求submodAux_57的上界。 -/
def PrimeCond_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K S κ κ' : Type) [Field K] [CommRing S]
    [Algebra K S]
  (n k k' : ℕ) (r : Pt p κ S) (e : κ' → κ), k ≤ k' → submodAux_57 p K n k (r ∘ e) ≤ submodAux_57 p K n k' r
/-- 汇集addLtCard、degree_lt等数据。 -/
structure ShapeKind.PrimeCharPMvPolyWittVectorData {s r : ℕ} {φ : Type} (P : ShapeKind s r φ) (p : ℕ) [Fact p.Prime]
    (m D W T θ B e t g : ℕ)
    (K S η : Type) [Field K] [CharP K p] [Field S] [Algebra K S]
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
    (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) : Prop where
  addLtCard : P.NumHt W T θ g
  degree_lt : D + 1 ≤ T
  normLePow : 2 * (s + r) ^ 2 * (D + 1) < B
  size : m + s + r + W + T + B + t ≤ g
  hGLtP : g < p
  equations : ∀ i, (ρ i).totalDegree ≤ g
  primeCharP_3 : SupportNatAbsCond p m K ρ D W θ Q
  valuationIff_16 : AevalEqMatrixDependent_2 p m ρ θ g Q
  aevalPderiv : FilterAevalEqCond_2 p m B (T - 1) Q
  completionGt : P.SignVec z D W T e t
  units : P.FieldEqSubmatrixCond z (FilterAevalEqCond p m K w g)
  matrixDependent_2 : FilterAevalEqCond p m K w g (mvPolyWittVector p K z.x (matrixDependent ρ))
  elements : P.EvalEqShapeCond z (OfEquivEquivCond p K (m + 1) w g)
namespace ShapeKind
variable {s r : ℕ} {φ R : Type} [CommRing R] (P : ShapeKind s r φ) (z : IterateClass s r φ R)
/-- 逐点定义matrixAux_75。 -/
def matrixAux_75 (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l k => z.x l * P.fldE z j l k
/-- 逐点定义chartA。 -/
def chartA (j : Fin (s + 1)) (f : φ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l i =>
  z.x l * (z.y j f (some l, i) + ((P.shape f).e l : R) * z.y j f (none, i) * Ring.inverse
      (z.u (P.shape f).real))
/-- 要求domDeg等条件至少一项成立。 -/
def UnivSupCond_2 (p m T j : ℕ) (I : ProjH fun _ : Fin (s + r) => m + 1) : Prop :=
  (∃ k, T * p ^ m ≤ domDeg p I k) ∨
  ∑ k : Fin (s + r) with j ≤ k.val, domDeg p I k + P.y j * p ^ m < (s + r - j) * T * p ^ m ∨
  ∑ k, P.σ j k * domDeg p I k + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m
end ShapeKind
/-- 用幂运算定义sm89。 -/
def sm89 {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m Γ T θ' j : ℕ) {K S : Type} [Field K]
    [CommRing S]
    [Algebra K S] (P : ShapeKind s r φ) (z : IterateClass s r φ (WittVector p S))
        (Q : MatCoeffCarrier K (m + 1) (Fin s ⊕ Fin r)) :
    Set S :=
  {c | ∃ I, index p m Γ I < (θ' + 1) * p ^ m ∧ P.UnivSupCond_2 p m T j I ∧
      (filter3 p m z.x (P.matrixAux_75 z j) Q).coeff I = c}
/-- 逐点定义submodAux_161。 -/
def submodAux_161 {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m k : ℕ) {K S : Type} [Field K]
    [CommRing S]
    [Algebra K S] (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K))
        (z : IterateClass s r φ (WittVector p S)) :
    Submodule K S :=
  submodAux_57 p K (m + 1) k (evalEqZero_4 (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)
/-- 定义wittVector_39的取值规则。 -/
def wittVector_39 (m D n : ℕ) : ℕ := 2 * m * ((n - 1) * (D + 1) + 3) + 2
/-- 由wittVector_39构造wittVector_36。 -/
def wittVector_36 (m D n : ℕ) : ℕ := wittVector_39 m D n * ((n - 1) * (D + 1) + 1)
/-- 要求属于submodAux_161。 -/
def PrimeCharPCond_171 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKind s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : ProjH fun _ : Fin (s + r) => m + 1),
  P.PrimeCharPMvPolyWittVectorData p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  SmH p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  ∑ i : Fin (s + r) with s ≤ i.val, domDeg p I i + P.y s * p ^ m < r * T * p ^ m →
  (filter3 p m z.x (P.matrixAux_75 z s) Q).coeff I ∈
    (𝔅 ⊔ submodAux_161 p m k ρ z) * submodAux_17 p K (m + 1) w ((2 * g + k + 2) ^ 10 : ℕ)
/-- 要求属于Submodule.span。 -/
def PrimeCharPCond_150 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKind s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1))
  (f : φ) (I : ProjH fun _ : Fin (s + r) => m + 1),
  P.PrimeCharPMvPolyWittVectorData p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  SmH p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).valuationEqOne_2 D W * p ^ m) *
      (filter3 p m z.x (P.chartA z j f) Q).coeff I ∈
    Submodule.span K {(∏ l, (z.x l).coeff 0) ^ (D * p ^ m)} *
      submodAux_17 p K (m + 1) (P.evalE2 z (some j) f) ((k + 2) ^ 10 : ℕ) ⊔
    𝔅 * submodAux_17 p K (m + 1) w ((g + k + 2) ^ 10 : ℕ)
/-- 要求属于submodAux_17。 -/
def PrimeCharPCond_151 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKind s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1))
  (f : φ),
  P.PrimeCharPMvPolyWittVectorData p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  SmH p m Γ θ' z.x Q 𝔅 → (∀ I : ProjH fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, domDeg p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (filter3 p m z.x (P.matrixAux_75 z j) Q).coeff I ∈ 𝔅) →
  ∀ I : ProjH fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, domDeg p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (filter3 p m z.x (P.chartA z j f) Q).coeff I ∈ 𝔅 * submodAux_17 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)
/-- 要求属于Submodule.span。 -/
def PrimeCharPCond_92 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKind s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1))
  (f : φ) (I : ProjH fun _ : Fin (s + r) => m + 1),
  P.PrimeCharPMvPolyWittVectorData p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  SmH p m Γ θ' z.x Q 𝔅 → (∀ I' : ProjH fun _ : Fin (s + r) => m + 1,
          index p m Γ I' < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, domDeg p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (filter3 p m z.x (P.matrixAux_75 z j) Q).coeff I' ∈ 𝔅) →
  index p m Γ I < (θ' + 1) * p ^ m → (∀ i, domDeg p I i ≤ T * p ^ m) →
  ∑ i, P.σ j i * domDeg p I i + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m →
  (filter3 p m z.x (P.matrixAux_75 z j) Q).coeff I ∈
    Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      submodAux_17 p K (m + 1) (P.evalE2 z (some j) f) (2 * (g + k + 2) ^ 10 : ℕ) ⊔
    𝔅 * submodAux_17 p K (m + 1) w (2 * (g + k + 2) ^ 10 : ℕ)
/-- 要求所需的M存在。 -/
def PrimeCharPCond_194 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g : ℕ) (K S η : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKind s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (j : Fin (s + 1)),
      P.PrimeCharPMvPolyWittVectorData p m D W T θ B e t g K S η ρ Q z w →
  ∃ M : Matrix (Fin (s + r)) (Fin s ⊕ Fin r) (WittVector p S), M * P.matrixAux_75 z j = 1 ∧
      P.matrixAux_75 z j * M = 1 ∧
    ∀ i l, OfEquivEquivCond p K (m + 1) w ((g + 2) ^ 3 : ℕ) (M i l)
/-- 要求属于submodAux_17。 -/
def PrimeCharPCond_181 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKind s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : ℕ),
      P.PrimeCharPMvPolyWittVectorData p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k → P.j₁ ≤ j → j < s →
  sm89 p m Γ T θ' (j + 1) P z Q ⊆ (𝔅 : Set S) →
  ∀ I : ProjH fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j ≤ i.val, domDeg p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (filter3 p m z.x (P.matrixAux_75 z j) Q).coeff I ∈ 𝔅 * submodAux_17 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)
/-- 要求SmH。 -/
def PrimeCharPCond_149 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKind s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S),
      P.PrimeCharPMvPolyWittVectorData p m D W T θ B e t g K S η ρ Q z w →
  Γ = wittVector_39 m D (s + r) → θ' ≤ wittVector_36 m D (s + r) → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  sm89 p m Γ T θ' P.j₁ P z Q ⊆ (𝔅 : Set S) →
  SmH p m Γ (θ' + 1) z.x Q (𝔅 * submodAux_17 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ))
/-- 要求sm89的包含关系。 -/
def PrP3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : ShapeKind s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔄 : Submodule K S) (j : Fin (s + 1))
  (f : φ), P.PrimeCharPMvPolyWittVectorData p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
      SmH p m Γ θ' z.x Q (𝔄 * submodAux_17 p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)) →
  P.j₁ ≤ j.val → (∀ j' : ℕ, j.val < j' → j' ≤ s → sm89 p m Γ T θ' j' P z Q ⊆ (𝔄 : Set S)) →
  sm89 p m Γ T θ' j P z Q ⊆ ((Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      submodAux_17 p K (m + 1) (P.evalE2 z (some j) f) ((2 * g + k + 2) ^ 11 : ℕ) ⊔
    (𝔄 ⊔ submodAux_161 p m k ρ z) * submodAux_17 p K (m + 1) w ((2 * g + k + 2) ^ 11 : ℕ) :
        Submodule K S) : Set S)
/-- 要求所需的e存在。 -/
def PrimeCharPCond_179 (G : ℕ → ℕ → ℕ) : Prop := ∀ m D : ℕ, ∃ e ≤ G m (D + 1),
    ∀ (p : ℕ) [Fact p.Prime] (W T θ B t g k : ℕ)
  (K S η : Type) [Field K] [CharP K p] [Infinite K] [Field S] [Algebra K S] (s r : ℕ) (φ : Type)
  (P : ShapeKind s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : MatCoeffCarrier K (m + 1) (Fin s ⊕ Fin r))
  (z : IterateClass s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S),
      P.PrimeCharPMvPolyWittVectorData p m D W T θ B e t g K S η ρ Q z w →
  G m (D + 1) ≤ g → (g + 2) ^ 4 ≤ k → SmH p m (wittVector_39 m D (s + r))
      (wittVector_36 m D (s + r) + 1) z.x Q 𝔅 →
  (∀ f, (z.x P.l₁).coeff 0 ^ (e * p ^ m) ∈ Submodule.span K {(z.β none f).coeff 0 ^ p ^ m} *
      submodAux_17 p K (m + 1) (P.evalE2 z none f) k ⊔ 𝔅 * submodAux_17 p K (m + 1) w k) ∧
    ∃ y ∈ submodAux_17 p K (m + 1) w k, (z.x P.l₁).coeff 0 ^ (e * p ^ m) * y = 1
/-- 要求PrimeCharPCond_171。 -/
def PrimeCondCond_3 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PrimeCharPCond_56 → PrimeCharPCond_54 → PrimeSupportCond_2 →
    PrimeCond_8 → PrimeCharPCond_171
/-- 要求PrimeCharPCond_150。 -/
def PrimeCondCond_8 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PrimeCharPCond_53 → PrimeCond_17 → PrimeSupportCond_2 →
    PrimeCharPCond_150
/-- 要求PrimeCharPCond_151。 -/
def WittVectorCond_8 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PrimeCharPCond_19 → PrimeCharPCond_5 → PrimeCharPCond_151
/-- 要求PrimeCharPCond_92。 -/
def WittVectorCond_7 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PrimeCharPCond_19 → PrimeCharPCond_20 → PrimeCharPCond_34 →
    PrimeSupportCond_2 →
  PrimeCharPCond_150 → PrimeCharPCond_151 → PrimeCharPCond_92
/-- 要求PrimeCharPCond_194。 -/
def WittVectorCond_9 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PrimeCharPCond_194
/-- 要求PrimeCharPCond_181。 -/
def PrimeCondCond_9 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PrimeCharPCond_19 → PrimeCharPCond_5 → PrimeCharPCond_194 →
    PrimeCharPCond_181
/-- 要求PrimeCharPCond_149。 -/
def PrimeCondCond_2 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PrimeCharPCond_19 → PrimeShiftCond_2 → PrimeSupportCond_2 → PrimeCharPCond_194 →
    PrimeCharPCond_149
/-- 要求PrP3。 -/
def PrimeCondCond_7 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PrimeCharPCond_20 → PrimeSupportCond_2 → PrimeCharPCond_171 → PrimeCharPCond_92 →
    PrimeCharPCond_181 →
  PrP3
/-- 要求PrimeCharPCond_179。 -/
def PrimeCondCond_4 : Prop := UniformlyEncardCond.PrimeCharPCond_2 → PrimeCond_14 → ∀ G, PrP11 G → PrimeCharPCond_179 G
/-- 要求LenCond。 -/
def PrimeCondCond_5 : Prop := SubmodLenCond_2 → UniformlyEncardCond.PrimeCharPCond_2 → PrimeSupportCond_2 → PrimeCharPCond_71 →
    PrimeCond_8 →
  PrimeCond_14 → PrP3 → PrimeCharPCond_149 → ∀ G, PrimeCharPCond_179 G → LenCond G
end Arithmetic.FixedDegree
end
end

/- P.M19414 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree.MapCoeffCoeffXTheory
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
/-- 汇集mono、one等数据。 -/
structure SubmodMonoMonotoneErwData {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (Φ : ℤ → Submodule K S) : Prop where
  mono : Monotone Φ
  one : (1 : S) ∈ Φ 0
  mul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)
/-- 要求属于Finsupp.weight。 -/
def smCompletion (p m : ℕ) {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (Φ : ℤ → Submodule K S) (ω : (inrE fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (psIdl S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))
section smCompletion
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
  {Φ : ℤ → Submodule K S} {ω : (inrE fun _ : κ => m + 1) → ℤ}
/-- 化简后证明smCompletion。 -/
theorem smCompletion.aevalIff (γ : ℤ) : smCompletion p m Φ ω γ 0 := by
  intro j _ I
  simp
/-- 由多项式不等式推出smCompletion。 -/
theorem smCompletion.mono (hΦ : SubmodMonoMonotoneErwData Φ) {γ γ' : ℤ} (h : γ' ≤ γ) {a} (ha : smCompletion p m Φ ω γ a) :
    smCompletion p m Φ ω γ' a := by
  intro j hj I
  refine hΦ.mono ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith
/-- 由hSub推出smCompletion等条件同时成立。 -/
theorem smCompletion.add [CharP K p] (hSub : PhaseSurjectiveSurjectivePhaseData) (hΦ : SubmodMonoMonotoneErwData Φ) {γ : ℤ} {a b}
    (ha : smCompletion p m Φ ω γ a) (hb : smCompletion p m Φ ω γ b) : smCompletion p m Φ ω γ (a + b) ∧ smCompletion p m Φ ω γ (-a) :=
  (hSub p m K S κ Φ ω hΦ.mono hΦ.one hΦ.mul).1 γ a b ha hb
/-- 由hSub推出smCompletion。 -/
theorem smCompletion.mul [CharP K p] (hSub : PhaseSurjectiveSurjectivePhaseData) (hΦ : SubmodMonoMonotoneErwData Φ) {γ γ' : ℤ} {a b}
    (ha : smCompletion p m Φ ω γ a) (hb : smCompletion p m Φ ω γ' b) : smCompletion p m Φ ω (γ + γ') (a * b) :=
  (hSub p m K S κ Φ ω hΦ.mono hΦ.one hΦ.mul).2.1 γ γ' a b ha hb
/-- 改写后证明smCompletion。 -/
theorem smCompletion.midFldGt [CharP K p] (hSub : PhaseSurjectiveSurjectivePhaseData) (hΦ : SubmodMonoMonotoneErwData Φ) {γ : ℤ} {a b}
    (ha : smCompletion p m Φ ω γ a) (hb : smCompletion p m Φ ω γ b) : smCompletion p m Φ ω γ (a - b) := by
  rw [sub_eq_add_neg]
  exact (smCompletion.add hSub hΦ ha (smCompletion.add hSub hΦ hb hb).2).1
/-- 用归纳法证明smCompletion。 -/
theorem smCompletion.mprA [CharP K p] (hSub : PhaseSurjectiveSurjectivePhaseData) (hΦ : SubmodMonoMonotoneErwData Φ) {γ : ℤ} {ι : Type}
    (s : Finset ι) (f : ι → WittVector p (psIdl S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, smCompletion p m Φ ω γ (f i)) : smCompletion p m Φ ω γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (smCompletion.aevalIff γ : smCompletion p m Φ ω γ 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (smCompletion.add hSub hΦ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).1
/-- 改写后证明smCompletion。 -/
private theorem smCompletion.ackMem (hΦ : SubmodMonoMonotoneErwData Φ) :
    smCompletion p m Φ ω 0 (1 : WittVector p (psIdl S fun _ : κ => m + 1)) := by
  classical
  intro j _ I
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.one_coeff_zero, MvPolynomial.coeff_one]
    split_ifs with h
    · subst h
      simpa using hΦ.one
    · exact zero_mem _
  · rw [WittVector.one_coeff_eq_of_pos (p := p) (R := psIdl S fun _ : κ => m + 1) (hn := hj0),
        MvPolynomial.coeff_zero]
    exact zero_mem _
/-- 用归纳法证明smCompletion。 -/
theorem smCompletion.inlMemInr [CharP K p] (hSub : PhaseSurjectiveSurjectivePhaseData) (hΦ : SubmodMonoMonotoneErwData Φ) {ι : Type}
    (s : Finset ι) (g : ι → ℤ) (f : ι → WittVector p (psIdl S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, smCompletion p m Φ ω (g i) (f i)) : smCompletion p m Φ ω (∑ i ∈ s, g i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (smCompletion.ackMem hΦ : smCompletion p m Φ ω 0 (1 : WittVector p (psIdl S fun _ : κ => m + 1)))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact smCompletion.mul hSub hΦ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 用归纳法证明smCompletion。 -/
theorem smCompletion.pow [CharP K p] (hSub : PhaseSurjectiveSurjectivePhaseData) (hΦ : SubmodMonoMonotoneErwData Φ) {γ : ℤ} {a}
    (ha : smCompletion p m Φ ω γ a) (n : ℕ) : smCompletion p m Φ ω (n * γ) (a ^ n) := by
  induction n with
  | zero => simpa using (smCompletion.ackMem hΦ : smCompletion p m Φ ω 0 (1 : WittVector p (psIdl S fun _ : κ => m + 1)))
  | succ n ih =>
    rw [pow_succ]
    have e : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [e]
    exact smCompletion.mul hSub hΦ ih ha
/-- 改写后证明smCompletion。 -/
theorem smCompletion.algebraMapEq_31 {γ : ℤ} (s : WittVector p S)
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    smCompletion p m Φ ω γ (WittVector.map (C : S →+* psIdl S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    simpa using hs j hj
  · exact zero_mem _
/-- 分情形证明smCompletion。 -/
theorem smCompletion.aevalId (hΦ : SubmodMonoMonotoneErwData Φ) {γ : ℤ} (a : κ)
    (h : ∀ j (hj : j < m + 1), (p : ℤ) ^ j * (γ - 2 * j) ≤ ω ⟨(a, j), hj⟩) :
    smCompletion p m Φ ω γ (aevalId p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := by omega
  have hc : (APF.PPM.WCP.aevalId p (fun _ : κ => m + 1) S a).coeff j =
      MvPolynomial.X (⟨(a, j), hj'⟩ : inrE fun _ : κ => m + 1) := by
    simp [APF.PPM.WCP.aevalId, hj]
    rfl
  rw [hc]
  by_cases h' : Finsupp.single (⟨(a, j), hj'⟩ : inrE fun _ : κ => m + 1) 1 = I
  swap
  · have : (MvPolynomial.X (⟨(a, j), hj'⟩ : inrE fun _ : κ => m + 1) : psIdl S fun _ : κ => m + 1).coeff
        I = 0 := by
      erw [MvPolynomial.coeff_X', if_neg h']
    erw [this]
    exact zero_mem _
  · subst h'
    erw [MvPolynomial.coeff_X]
    try erw [if_pos rfl]
    refine hΦ.mono ?_ hΦ.one
    have := h j hj'
    have hw : Finsupp.weight ω (Finsupp.single (⟨(a, j), hj'⟩ : inrE fun _ : κ => m + 1) 1) =
        ω ⟨(a, j), hj'⟩ := by
      first
        | (rw [Finsupp.weight_apply, Finsupp.sum_single_index] <;> simp)
        | (erw [Finsupp.weight_single]; simp)
    erw [hw]
    linarith
/-- 改写后证明属于Finsupp.weight。 -/
theorem smCompletion.monomialMemFinsupp [CharP K p] (hSub : PhaseSurjectiveSurjectivePhaseData) (hΦ : SubmodMonoMonotoneErwData Φ) {ι : Type}
    (γ : ι → ℤ) (z : Pt p ι (psIdl S fun _ : κ => m + 1)) (h : ∀ l, smCompletion p m Φ ω (γ l) (z l))
    (I' : ProjH fun _ : ι => m + 1) (I : ProjH fun _ : κ => m + 1) :
    (ev S _ z (monomial I' 1)).coeff I ∈
      Φ (Finsupp.weight ω I - Finsupp.weight
          (fun v => (p : ℤ) ^ v.1.2 * (γ v.1.1 - 2 * v.1.2)) I') := by
  have key := (hSub p m K S κ Φ ω hΦ.mono hΦ.one hΦ.mul).2.2 ι γ z h I' I
  have e : ev S (fun _ : ι => m + 1) z (MvPolynomial.monomial I' 1) =
      ev K (fun _ : ι => m + 1) z (MvPolynomial.monomial I' 1) := by
    simp only [ev, aeval_monomial, map_one, one_mul]
  rw [e]
  exact key
/-- 用归纳法证明smCompletion。 -/
theorem smCompletion.eval [CharP K p] (hSub : PhaseSurjectiveSurjectivePhaseData) (hΦ : SubmodMonoMonotoneErwData Φ) {ι B : Type}
    [CommRing B] (f : B →+* WittVector p (psIdl S fun _ : κ => m + 1))
    (z : ι → WittVector p (psIdl S fun _ : κ => m + 1)) (hf : ∀ b, smCompletion p m Φ ω 0 (f b))
    (hz : ∀ l, smCompletion p m Φ ω 0 (z l)) (F : MvPolynomial ι B) : smCompletion p m Φ ω 0 (eval₂ f z F) := by
  induction F using MvPolynomial.induction_on with
  | C b => rw [eval₂_C]; exact hf b
  | add P Q hP hQ => rw [eval₂_add]; exact (smCompletion.add hSub hΦ hP hQ).1
  | mul_X P n hP =>
    rw [eval₂_mul, eval₂_X]
    have := smCompletion.mul hSub hΦ hP (hz n)
    rwa [add_zero] at this
/-- 由整数约束推出smCompletion。 -/
theorem smCompletion.submodCompletionEval_2 [CharP K p] (hSub : PhaseSurjectiveSurjectivePhaseData) (hΦ : SubmodMonoMonotoneErwData Φ) {ι B : Type}
    [CommRing B] (f : B →+* WittVector p (psIdl S fun _ : κ => m + 1))
    (z : ι → WittVector p (psIdl S fun _ : κ => m + 1)) (hf : ∀ b, smCompletion p m Φ ω 0 (f b))
    (hz : ∀ l, smCompletion p m Φ ω (-1) (z l)) (F : MvPolynomial ι B) {d : ℕ} (hF : F.totalDegree ≤ d) :
    smCompletion p m Φ ω (-d) (eval₂ f z F) := by
  classical
  rw [F.as_sum, eval₂_sum]
  refine smCompletion.mprA hSub hΦ _ _ fun s hs => ?_
  rw [eval₂_monomial]
  have hprodA : smCompletion p m Φ ω (∑ i ∈ s.support, ((s i : ℕ) : ℤ) * (-1))
      (∏ i ∈ s.support, z i ^ s i) :=
    smCompletion.inlMemInr hSub hΦ s.support _ (fun i => z i ^ s i) fun i _ => smCompletion.pow hSub hΦ (hz i) (s i)
  have hmul := smCompletion.mul hSub hΦ (hf (F.coeff s)) hprodA
  refine smCompletion.mono hΦ ?_ hmul
  have hdegAux : (s.sum fun _ e => e) ≤ F.totalDegree := le_totalDegree hs
  have hsum : (∑ i ∈ s.support, ((s i : ℕ) : ℤ)) = ((s.sum fun _ e => e : ℕ) : ℤ) := by
    simp [Finsupp.sum]
  simp only [mul_neg, mul_one, Finset.sum_neg_distrib, zero_add, hsum]
  omega
/-- 用归纳法证明smCompletion等条件同时成立。 -/
theorem smCompletion.eval10 [CharP K p] (hSub : PhaseSurjectiveSurjectivePhaseData) (hΦ : SubmodMonoMonotoneErwData Φ) {ι B : Type}
    [Fintype ι] [CommRing B] (f : B →+* WittVector p (psIdl S fun _ : κ => m + 1))
    (x y : ι → WittVector p (psIdl S fun _ : κ => m + 1)) (hf : ∀ b, smCompletion p m Φ ω 0 (f b))
    (hx : ∀ l, smCompletion p m Φ ω 0 (x l)) {γ : ℤ} (hγ : 0 ≤ γ) (hy : ∀ l, smCompletion p m Φ ω γ (y l))
    (F : MvPolynomial ι B) :
    smCompletion p m Φ ω γ (eval₂ f (fun l => x l + y l) F - eval₂ f x F) ∧
      smCompletion p m Φ ω (2 * γ) (eval₂ f (fun l => x l + y l) F - eval₂ f x F -
        ∑ l, eval₂ f x (pderiv l F) * y l) := by
  classical
  have hxy : ∀ l, smCompletion p m Φ ω 0 (x l + y l) :=
    fun l => (smCompletion.add hSub hΦ (hx l) (smCompletion.mono hΦ hγ (hy l))).1
  induction F using MvPolynomial.induction_on with
  | C b =>
    simp only [eval₂_C, sub_self, pderiv_C, eval₂_zero, zero_mul, Finset.sum_const_zero]
    exact ⟨smCompletion.aevalIff γ, smCompletion.aevalIff _⟩
  | add P Q hP hQ =>
    have e1 : eval₂ f (fun l => x l + y l) (P + Q) - eval₂ f x (P + Q) =
        (eval₂ f (fun l => x l + y l) P - eval₂ f x P) +
          (eval₂ f (fun l => x l + y l) Q - eval₂ f x Q) := by
      simp only [eval₂_add]; ring
    have e2 : eval₂ f (fun l => x l + y l) (P + Q) - eval₂ f x (P + Q) -
        ∑ l, eval₂ f x (pderiv l (P + Q)) * y l =
        (eval₂ f (fun l => x l + y l) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * y l) +
          (eval₂ f (fun l => x l + y l) Q - eval₂ f x Q - ∑ l, eval₂ f x (pderiv l Q) * y l) := by
      simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [e2, e1]
    exact ⟨(smCompletion.add hSub hΦ hP.1 hQ.1).1, (smCompletion.add hSub hΦ hP.2 hQ.2).1⟩
  | mul_X P n hP =>
    have hs : ∑ l, eval₂ f x (pderiv l (P * X n)) * y l =
        eval₂ f x P * y n + x n * ∑ l, eval₂ f x (pderiv l P) * y l := by
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_X,
        (add_mul), Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_eq_single n]
        · simp
        · intro l _ hl
          simp [Pi.single_apply, Ne.symm hl]
        · simp
      · refine Finset.sum_congr rfl fun l _ => ?_
        ring
    have e1 : eval₂ f (fun l => x l + y l) (P * X n) - eval₂ f x (P * X n) =
        (eval₂ f (fun l => x l + y l) P - eval₂ f x P) * (x n + y n) + eval₂ f x P * y n := by
      simp only [eval₂_mul, eval₂_X]; ring
    have e2 : eval₂ f (fun l => x l + y l) (P * X n) - eval₂ f x (P * X n) -
        ∑ l, eval₂ f x (pderiv l (P * X n)) * y l =
        (eval₂ f (fun l => x l + y l) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * y l) * x n +
          (eval₂ f (fun l => x l + y l) P - eval₂ f x P) * y n := by
      rw [hs]; simp only [eval₂_mul, eval₂_X]; ring
    rw [e2, e1]
    have hPx := smCompletion.eval hSub hΦ f x hf hx P
    have a1 := smCompletion.mul hSub hΦ hP.1 (hxy n)
    have a2 := smCompletion.mul hSub hΦ hPx (hy n)
    rw [add_zero] at a1
    rw [zero_add] at a2
    have b1A := smCompletion.mul hSub hΦ hP.2 (hx n)
    have b2A := smCompletion.mul hSub hΦ hP.1 (hy n)
    rw [add_zero] at b1A
    rw [← two_mul] at b2A
    exact ⟨(smCompletion.add hSub hΦ a1 a2).1, (smCompletion.add hSub hΦ b1A b2A).1⟩
end smCompletion
section erwAux_2
variable {K S μ : Type} [Field K] [CommRing S] [Algebra K S]
/-- 逐点定义mvPolyAux_29。 -/
def mvPolyAux_29 (p m : ℕ) (Ψ : ℤ → ℕ → Submodule K S) (n : ℤ) :
    Submodule K (psIdl S fun _ : μ => m + 1) :=
  { carrier := {f | ∀ d, f.coeff d ∈ Ψ n (Finsupp.weight
        (fun v : inrE fun _ : μ => m + 1 => p ^ v.1.2) d)}
  , add_mem' := by
      intro a b ha hb d
      rw [MvPolynomial.coeff_add]
      exact add_mem (ha d) (hb d)
    zero_mem' := by
      intro d
      simp
    smul_mem' := by
      intro c a ha d
      rw [MvPolynomial.coeff_smul]
      exact Submodule.smul_mem _ c (ha d) }
/-- 改写后证明mvPolyAux_29。 -/
theorem mvPolyAux_188 {p m : ℕ} {Ψ : ℤ → ℕ → Submodule K S}
    (hmono : ∀ U a b, a ≤ b → Ψ a U ≤ Ψ b U) (h1 : (1 : S) ∈ Ψ 0 0)
    (hmul : ∀ a b U U', Ψ a U * Ψ b U' ≤ Ψ (a + b) (U + U')) :
    SubmodMonoMonotoneErwData (mvPolyAux_29 (μ := μ) p m Ψ) := by
  classical
  refine ⟨fun a b hab f hf d => hmono _ a b hab (hf d), fun d => ?_, fun a b => ?_⟩
  · rw [MvPolynomial.coeff_one]
    split_ifs with h
    · subst h; simpa using h1
    · exact zero_mem _
  · rw [Submodule.mul_le]
    intro f hf g hg d
    rw [MvPolynomial.coeff_mul]
    refine Submodule.sum_mem _ fun matrixAux_113 huv => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have := hmul a b _ _ (Submodule.mul_mem_mul (hf matrixAux_113.1) (hg matrixAux_113.2))
    rwa [← map_add, huv] at this
end erwAux_2
end Arithmetic.FixedDegree.MapCoeffCoeffXTheory
end
end

/- P.M33132 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
namespace Arithmetic.FixedDegree
/-- 由span推出LenCondCardCondCond。 -/
theorem spanLinear (chain : SubmodLenCond_2) (mono : PrimeCharPCond_54) (wittVectorMatrix : PrimeShiftCond_2)
    (change : PrimeCharPCond_5) (weight : PrimeSupportCond_2) (degree : PrimeCond_14)
    (smLeSum : PrimeCond_17)
    (wittVectorCoeffCond : PrimeCharPCond_71) (primeCond_28 : PrimeCond_8) (top : PrimeCondCond_3) (matrixAux_75 : PrimeCondCond_8)
    (polyMvP2 : WittVectorCond_8) (mvP4 : WittVectorCond_7) (inverse : WittVectorCond_9)
    (algebraicIndependentGtIdeal : PrimeCondCond_9)
    (shift : PrimeCondCond_2) (step : PrimeCondCond_7) (midCells : PrimeCondCond_4) (lLeSr : PrimeCondCond_5) :
    LenCondCardCondCond := by
  intro span linear existsMvPolyAeval_3 normal chartA polyAux_3 G hG
  have inv := inverse span
  exact lLeSr chain span weight wittVectorCoeffCond primeCond_28 degree
    (step span existsMvPolyAeval_3 weight (top span normal mono weight primeCond_28)
      (mvP4 span linear existsMvPolyAeval_3 polyAux_3 weight (matrixAux_75 span chartA smLeSum weight)
        (polyMvP2 span linear change))
      (algebraicIndependentGtIdeal span linear change inv))
    (shift span linear wittVectorMatrix weight inv) G (midCells span degree G hG)
end Arithmetic.FixedDegree
namespace Arithmetic.FixedDegree
open NumberField Matrix
/-- 改写后证明该结论。 -/
theorem matrixDetEqZeroOfColumnEqZero (hD : NumFieldMatrixCond_7) (hF : ArithFixedDegreeCond_5)
    (hE : ArithFixedDegreeCond_11) (hI : NumFieldMatrixCond_13) (hM : NumFieldMatrixCond_21)
    (hA : ArithFixedDegreeCond_15) (hP : NumFieldMatrixCond_14) : CardCondLenCondCond_4 := by
  intro hB F ι _ _ _ _ s V Φ S hV hΦ
  have hst : InjectiveMulVecCond V Φ S := ⟨hV, hΦ⟩
  obtain ⟨C, hC⟩ := hE (hF hD) F ι s V Φ S hst
  have hpos : ∀ k, 0 < infinitePlaceAux_2 V (fun i => C i k) := fun k =>
    (hI F ι s V _).2 hV fun h => hC.1 (Matrix.det_eq_zero_of_column_eq_zero k fun i =>
      congrFun h i)
  refine ⟨C, fun k => Real.log (infinitePlaceAux_2 V (fun i => C i k)), hC.1, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Real.log_le_log (hpos a) (hM F ι s V Φ C hC hab)
  · intro l k
    refine ⟨fun w => ?_, fun w => ?_⟩
    · have h := (hC.2 k).1 w l
      rw [← Matrix.mul_assoc]
      exact h
    · rw [Real.exp_log (hpos k)]
      exact (hI F ι s V (fun i => C i k)).1 w l
  · intro k
    rw [Real.log_le_iff_le_exp (hpos k)]
    exact hA hB F ι s V Φ S hst C hC k
  · intro j T o o' h₁ h₂
    exact hP F ι s V Φ S hst C hC j T o o' h₁ h₂
end Arithmetic.FixedDegree
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial NumberField Module APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.V.EffectiveForm modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps Arithmetic.RelativeForm
open Arithmetic.One (lead AbsValMatrixCond)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open AbcStatement (ht)
open Fintype (card)
section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
/-- 逐点定义matrixAux_153。 -/
def matrixAux_153 {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) : Matrix ι (Fin s) F :=
  fun l a => V a l / x l
/-- 按条件分段定义matrixAux_138。 -/
def matrixAux_138 (κ : DepTauDep ι) (u : F) : Matrix ι ι F :=
  if κ.kind = 1 then (Matrix.updateCol (1 : Matrix ι ι F) κ.i₀ fun l => (κ.e l : F) / u)⁻¹
  else 1
/-- 要求det不等。 -/
def DetMulVecCond (x : ι → F) (Φ : FinitePlace F → Matrix ι ι F) (S : Finset (FinitePlace F)) :
    Prop :=
  ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1) ∧
    ∀ v : ι → F, (∀ l, w ((Φ w).mulVec (fun l => v l / x l) l) ≤ 1) → IdealAbsNormCond w x v
/-- 要求Matrix等条件同时成立。 -/
def MatrixDetCond_13 {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) (Φ : FinitePlace F → Matrix ι ι F)
    (ν : Matrix ι (Fin s) F) (L : Fin s → ℝ) : Prop :=
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ ν = matrixAux_153 x V * C) ∧ Monotone L ∧
  (∀ l a, (∀ w : FinitePlace F, w ((Φ w * ν) l a) ≤ 1) ∧
    ∀ w : InfinitePlace F, w (ν l a) ≤ Real.exp (L a)) ∧
  (∀ a, L a ≤ ∑ l, ∑ b, ht (matrixAux_153 x V l b) + 2 * cfAux_2 F) ∧
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ), (∀ w ∈ T, ∀ τ, w (lead (Φ w * ν) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead ν τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * cfAux_2 F)
/-- 要求ht等条件同时成立。 -/
def InfinitePlaceShiftCondCond (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infPlace : InfinitePlace F → DepTauDep ι)
    (κ₁ : FinitePlace F → DepTauDep ι) (S : Finset (FinitePlace F)) : Prop :=
  (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
  (∀ w, (infPlace w).ShiftCond W ∧ (infPlace w).real = true ∧ (infPlace w).kind = 2 ∧ w (u true) ≤ 1 ∧
    ∀ l, w (x l * u true ^ (-(infPlace w).e l)) ≤ 1 ∧ w (u true ^ ((infPlace w).e l + 1) / x l) ≤ 1) ∧
  (∀ w, (κ₁ w).ShiftCond W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧
    w (u false) ≤ 1 ∧
    (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
      w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
    ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
  -(∑ w : InfinitePlace F, w.mult * (infPlace w).valuationEqOne_2 D W * Real.log (w (u true)) +
    ∑ w ∈ S, (κ₁ w).valuationEqOne_2 D W * Real.log (w (u false))) ≤
    (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) +
      finrank ℚ F * (10 * (K + 1) ^ 2 * J)
end Defs
/-- 要求QuotOfSize。 -/
def MatrixRelativeInequalityAtCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r g : ℕ)
  (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A, 𝓛.CardAbs g → s + r ≤ g →
  RelativeTangentData 𝓛 c x V A → ∀ a l, QuotOfSize ((g + 1) ^ 3) (Sum.elim c x) (V a l)
/-- 要求DetMulVecCond。 -/
def NumFieldInfinitePlaceCond_6 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infPlace : InfinitePlace F → DepTauDep ι)
  (κ₁ : FinitePlace F → DepTauDep ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  InfinitePlaceShiftCondCond K D W x J u infPlace κ₁ S → DetMulVecCond x (fun w => matrixAux_138 (κ₁ w) (u false)) S
/-- 要求所需的ν存在。 -/
def NumFieldMatrixCond_52 : Prop := ∀ (F : Type) [Field F] [NumberField F] (k s r : ℕ)
  (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
  (Φ : FinitePlace F → Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) (S : Finset (FinitePlace F))
  (J : ℝ), 0 < k → (∀ l, x l ≠ 0) → (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  DetMulVecCond x Φ S → ¬ MatrixVecMulCond_2 x V (J / k) →
  ∃ ν L, MatrixDetCond_13 x V Φ ν L ∧ ∀ a, J / k < L a
/-- 要求所需的φ存在。 -/
def CardShiftCondCond : Prop := ∀ s r K W : ℕ, 0 < s → s + r ≤ K → (K + 1) ^ K ≤ W →
  ∃ (φ : Type) (_ : Fintype φ) (κ : φ → DepTauDep (Fin s ⊕ Fin r))
    (τ : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)),
    card φ ≤ (W + 2) ^ (4 * K) ∧ (∀ f, (κ f).ShiftCond W) ∧
      ∀ κ' : DepTauDep (Fin s ⊕ Fin r), κ'.ShiftCond W → ∀ τ', ∃ f, κ f = κ' ∧ τ f = τ'
/-- 要求幂的上界。 -/
def NumFieldHeightCond_13 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K W g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), K ≤ W → W ≤ g →
  (exLogCard 0 2 g : ℝ) * (height c + cfAux_2 F) ≤ J →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * cfAux_2 F ≤ J
/-- 要求所需的φ存在。 -/
def NumFieldInfinitePlaceCond_29 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (K k s r D W T θ y g : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A
  (J : ℝ) (u : Bool → F) (infPlace : InfinitePlace F → DepTauDep (Fin s ⊕ Fin r))
  (κ₁ : FinitePlace F → DepTauDep (Fin s ⊕ Fin r)) (S : Finset (FinitePlace F))
  (ν : Matrix (Fin s ⊕ Fin r) (Fin s) F) (L : Fin s → ℝ),
  0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W → (K + 1) ^ K ≤ W → r * T + 3 ≤ θ + y →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  𝓛.CardAbs g → RelativeTangentData 𝓛 c x V A → G g * (height c + cfAux_2 F) ≤ J → ∑ l, ht (x l) ≤ K * J →
  ¬ MatrixVecMulCond_2 x V (J / k) → (∀ a l, QuotOfSize ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
  InfinitePlaceShiftCondCond K D W x J u infPlace κ₁ S → MatrixDetCond_13 x V (fun w => matrixAux_138 (κ₁ w) (u false)) ν L →
  (∀ a, J / k < L a) →
  ∃ (φ : Type) (_ : Fintype φ) (P : ShapeKind s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧
    P.NumHt W T θ (G g) ∧ ∀ e : ℕ, ∃ (z : IterateClass s r φ F) (a : InfinitePlace F → φ)
      (b : FinitePlace F → φ), z.x = x ∧ P.SignVec z D W T e (G g) ∧ P.FieldEqSubmatrixCond z (· ≠ 0) ∧
      P.EvalEqShapeCond z (ht · ≤ G g * J) ∧ (∀ i, evalEqZero_4 (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.evalE2 z j (a w) i) ≤ 1) ∧
      (∀ j (w : FinitePlace F) i, w (P.evalE2 z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) →
        finrank ℚ F * J ≤ infinitePlaceMult_2 (z.β j) a b
/-- 要求该结论。 -/
def ArithFixedDegreeCond_18 : Prop := NumFieldMatrixCond_28 → NumFieldMatrixCond_52
/-- 要求该结论。 -/
def ArithFixedDegreeCond_21 : Prop := MonotoneCondCond → NumFieldHeightCond_13
/-- 要求exLogCard。 -/
def ArithFixedDegreeCond_53 : Prop := MonotoneCondCond → MvPolyBddDegreeCond → NumFieldQuotOfSizeCond (exLogCard 0 1) → AbsValMatrixCond →
  MatrixLeadCond → CardShiftCondCond → NumFieldInfinitePlaceCond_29 (exLogCard 0 2)
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm modularCard
open Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open Arithmetic.One (AbsValMatrixCond)
open AbcStatement (ht)
open Fintype (card)
/-- 要求MatrixVecMulCond_2。 -/
def NumFieldMatrixCond_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (x : Fin s ⊕ Fin 0 → F)
  (V : Matrix (Fin s) (Fin s ⊕ Fin 0) F) (X : ℝ), 0 < s → 0 ≤ X → (∀ l, x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) → MatrixVecMulCond_2 x V X
/-- 要求所需的l存在。 -/
def NumFieldRelativeInequalityAt_2 : Prop := MonotoneCondCond → NumFieldAbcStatementCond → NumFieldQuotOfSizeCond (exLogCard 0 1) →
  ∀ (F : Type) [Field F] [NumberField F] (k s r g : ℕ) (𝓛 : IsAlgClosedCharZeroCond_2 (Fin s) r) (c : 𝓛.γ → F)
    (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → k ≤ g → s + r ≤ g → RelativeTangentData 𝓛 c x V A →
    (∀ a l, QuotOfSize ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
    (exLogCard 0 2 g : ℝ) * (height c + cfAux_2 F) ≤ J → ¬ MatrixVecMulCond_2 x V (J / k) →
    ∃ l, J ≤ exLogCard 0 2 g * ht (x l)
/-- 要求维数的上界。 -/
def NumFieldInfinitePlaceCond_7 : Prop := ∀ (F ι φ : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infPlace : InfinitePlace F → DepTauDep ι)
  (κ₁ : FinitePlace F → DepTauDep ι) (S : Finset (FinitePlace F)) (sh : φ → DepTauDep ι)
  (a : InfinitePlace F → φ) (b : FinitePlace F → φ) (l₁ : ι) (e t : ℕ), (∀ l, x l ≠ 0) →
  InfinitePlaceShiftCondCond K D W x J u infPlace κ₁ S → (∀ w, sh (a w) = infPlace w) → (∀ w, sh (b w) = κ₁ w) →
  finrank ℚ F * t * ht (x l₁) ≤
    infinitePlaceMult_2 (fun f => x l₁ ^ (if 0 ≤ (sh f).e l₁ then e + t else e)) a b
/-- 要求对数的上界。 -/
def NumFieldInfinitePlaceCond_9 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (infPlace : InfinitePlace F → DepTauDep ι)
  (κ₁ : FinitePlace F → DepTauDep ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  InfinitePlaceShiftCondCond K D W x J u infPlace κ₁ S →
  -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) ≤ 2 * finrank ℚ F * ∑ l, ht (x l)
/-- 要求exLogCard。 -/
def ArithFixedDegreeCond_6 : Prop := MonotoneCondCond → MvPolyBddDegreeCond → NumFieldAbcStatementCond →
  NumFieldQuotOfSizeCond (exLogCard 0 1) → AbsValMatrixCond → MatrixLeadCond → CardShiftCondCond → NumFieldInfinitePlaceCond_29 (exLogCard 0 2)
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Arithmetic.V.SubIffFam Arithmetic.RelativeForm
open Arithmetic.One (AbsValMatrixCond)
/-- 由整数约束推出CardCondLenCondCond。 -/
theorem hbalancedNeZero (hq : MatrixRelativeInequalityAtCond) (hf : NumFieldInfinitePlaceCond_6)
    (hm : ArithFixedDegreeCond_18) (hc : CardShiftCondCond) (hs : ArithFixedDegreeCond_21) (hp : ArithFixedDegreeCond_6) :
    CardCondLenCondCond := by
  intro hF hB hBD hQ hP hLK hM hD F _ _ K k s r D W T θ y g 𝓛 c x V A J hk hs0 hK hbalanced hTSubsetIcc hKW
    hθ hT hTotalDegreeLeG hL isInt181 hJA hx hsvImpl
  have hx0 := isInt181.ne_zero
  have : Nonempty (Fin s ⊕ Fin r) := ⟨.inl ⟨0, hs0⟩⟩
  have hLeTransEq_106 : K ≤ W := le_trans (Nat.lt_pow_self (by omega : 1 < K + 1)).le hKW
  obtain ⟨u, infPlace, κ₁, S, hk'⟩ := hLK F (Fin s ⊕ Fin r) K D W x J (by simpa using hK) (by omega)
    (by omega) hx0 (hs hF F K W g 𝓛.γ c J hLeTransEq_106 hTotalDegreeLeG hJA) hx
  have hΦ := hf F _ K D W x J u infPlace κ₁ S hx0 hk'
  obtain ⟨ν, L, hν, hL'⟩ := hm hM F k s r x V _ S J hk hx0 isInt181.dual hΦ hsvImpl
  exact hp hF hB hBD hQ hP hD hc F K k s r D W T θ y g 𝓛 c x V A J u infPlace κ₁ S ν L hk hs0 hK hbalanced
    hTSubsetIcc hKW hθ hT hTotalDegreeLeG hL isInt181 hJA hx hsvImpl (hq F s r g 𝓛 c x V A hL (by omega) isInt181) hk' hν hL'
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm modularCard
open Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open Arithmetic.One (lead adjugateEqPerm)
open AbcStatement (ht)
open Fintype (card)
/-- 汇集K、D等数据。 -/
structure NumFieldMatrixInfinitePlaceData (F : Type) [Field F] [NumberField F] (s r : ℕ) where
  K : ℕ
  D : ℕ
  W : ℕ
  T : ℕ
  y : ℕ
  t : ℕ
  J : ℝ
  x : Fin s ⊕ Fin r → F
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) F
  L : Fin s → ℝ
  u : Bool → F
  infPlace : InfinitePlace F → DepTauDep (Fin s ⊕ Fin r)
  κ₁ : FinitePlace F → DepTauDep (Fin s ⊕ Fin r)
/-- 汇集π、l₁等数据。 -/
structure ShapeOrderClsShapeData (s r : ℕ) (φ : Type) where
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  l₁ : Fin s ⊕ Fin r
  shape : φ → DepTauDep (Fin s ⊕ Fin r)
  order : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)
  cls : DepTauDep (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ
namespace NumFieldMatrixInfinitePlaceData
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : NumFieldMatrixInfinitePlaceData F s r)
/-- 用指数函数定义evalIff。 -/
def evalIff : ℕ := ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊
/-- 取logEvalIff为Real.log d.evalIff。 -/
def logEvalIff : ℝ := Real.log d.evalIff
/-- 按条件分段定义size。 -/
def size (j : ℕ) (k : Fin (s + r)) : ℕ :=
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then
    ⌈(max (d.L ⟨k, h.2⟩) 0 + ((s + r) ^ 2 : ℕ) * Real.log 2) / d.logEvalIff⌉₊
  else ⌈((s + r) ^ 2 : ℕ) * Real.log 2 / d.logEvalIff⌉₊
/-- 按条件分段定义polyMvP2。 -/
def polyMvP2 (j : ℕ) : ℕ :=
  if s ≤ j then d.y else
    polyMvP2 (j + 1) + (2 * polyMvP2 (j + 1) + 1) * (j + 2) + 1 + 11 * (d.K + 1)
termination_by s - j
/-- 逐点定义first。 -/
def first : ℕ := max 1 (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card
/-- 按条件分段定义sizeAux_6。 -/
def sizeAux_6 (j : ℕ) : ℕ := if h : 0 < s + r then d.size j ⟨0, h⟩ else 0
/-- 按条件分段定义sizeAux_7。 -/
def sizeAux_7 (j : ℕ) : ℕ := if h : j - 1 < s + r then d.size j ⟨j - 1, h⟩ else 0
/-- 按条件分段定义exSubalgAlgIndep。 -/
def exSubalgAlgIndep (j : ℕ) : ℕ :=
  if j = d.first then
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + (d.polyMvP2 j + 3) * d.sizeAux_6 j -
      d.T * d.sizeAux_6 j
  else
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + d.polyMvP2 j * d.sizeAux_7 j -
      d.polyMvP2 (j - 1) * d.sizeAux_7 j
end NumFieldMatrixInfinitePlaceData
namespace NumFieldMatrixInfinitePlaceData
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : NumFieldMatrixInfinitePlaceData F s r) {φ : Type}
/-- 按条件分段定义fldE。 -/
def fldE (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  fun l k => if h : (k : ℕ) < j ∧ (k : ℕ) < s then d.ν l ⟨k, h.2⟩ else if l = π k then 1 else 0
/-- 按条件分段定义factorialAux_19。 -/
def factorialAux_19 (b : Bool) : F := if b then ((d.evalIff : ℕ) : F)⁻¹ else 1
/-- 逐点定义matrixAux_173。 -/
def matrixAux_173 (ch : ShapeOrderClsShapeData s r φ) (κ : DepTauDep (Fin s ⊕ Fin r)) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  matrixAux_138 κ (d.u κ.real) * d.fldE (ch.π j) j *
    Matrix.diagonal fun k => d.factorialAux_19 κ.real ^ d.size j k
end NumFieldMatrixInfinitePlaceData
section Factors
variable {F ι : Type} [Field F] {n : ℕ}
/-- 要求幂恒等式。 -/
def ComputableMatrixCond (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (Y : Matrix ι (Fin n) F)
    (B : Matrix (Fin n) (Fin n) F) : Prop :=
  M = Y * B ∧ (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, QuotOfSize ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, QuotOfSize ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue F ℝ, (∀ i l, w (One.adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧
      ∀ τ' j, w (lead M τ' j) ≤ c * w (lead M τ j)
open Classical in
/-- 按条件分段定义mulEqFactorial。 -/
def mulEqFactorial (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) :
    Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F :=
  if ∀ i, lead M τ i ≠ 0 then Classical.epsilon fun p => ComputableMatrixCond M τ p.1 p.2 else (M, 1)
/-- 逐点定义epsilonFinSumFinEquiv。 -/
def epsilonFinSumFinEquiv {s r : ℕ} (w : AbsoluteValue F ℝ) (M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F) :
    Fin (s + r) ≃ Fin s ⊕ Fin r :=
  @Classical.epsilon _ ⟨finSumFinEquiv.symm⟩ fun τ =>
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ)
end Factors
namespace NumFieldMatrixInfinitePlaceData
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : NumFieldMatrixInfinitePlaceData F s r) {φ : Type}
/-- 由mulEqFactorial构造matrixAux_155。 -/
def matrixAux_155 (ch : ShapeOrderClsShapeData s r φ) (f : φ) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F × Matrix (Fin (s + r)) (Fin (s + r)) F :=
  mulEqFactorial (d.matrixAux_173 ch (ch.shape f) j) (ch.order f (Fin.ofNat _ j))
/-- 组合各分量定义cardBd3。 -/
def cardBd3 (ch : ShapeOrderClsShapeData s r φ) : ShapeKind s r φ :=
  ⟨d.first, ch.π, d.size, d.polyMvP2, d.exSubalgAlgIndep, ch.shape, ch.l₁⟩
/-- 按条件分段定义finrankEqLogHeight。 -/
def finrankEqLogHeight (ch : ShapeOrderClsShapeData s r φ) (e : ℕ) : IterateClass s r φ F where
  x := d.x
  ν := d.ν
  u := d.u
  v := d.factorialAux_19
  u' f l := d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)
  t f l := d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0) /
    (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l))
  y j f q := match q.1 with
    | some l => if (ch.shape f).kind = 1 ∧ l = (ch.shape f).i₀ then 0
        else (d.matrixAux_155 ch f j).1 l q.2
    | none => if (ch.shape f).kind = 1 then (d.matrixAux_155 ch f j).1 (ch.shape f).i₀ q.2 else 0
  b j f q := (d.matrixAux_155 ch f j).2 q.1 q.2
  β o f := match o with
    | none => d.x ch.l₁ ^ (if 0 ≤ (ch.shape f).e ch.l₁ then e + d.t else e)
    | some j => (∏ l, d.x l) ^ d.D *
        (∏ i : Fin (s + r) with j.val ≤ i.val, (d.matrixAux_155 ch f j).2 i i) ^
          (d.T - 2 * d.polyMvP2 j - 1) /
        (d.u (ch.shape f).real ^ (ch.shape f).valuationEqOne_2 d.D d.W *
          d.factorialAux_19 (ch.shape f).real ^ d.exSubalgAlgIndep j)
/-- 逐点定义clsInfinitePlace。 -/
def clsInfinitePlace (ch : ShapeOrderClsShapeData s r φ) (w : InfinitePlace F) : φ :=
  ch.cls (d.infPlace w) fun j => epsilonFinSumFinEquiv w.1 (d.matrixAux_173 ch (d.infPlace w) j)
/-- 逐点定义clsMatrix。 -/
def clsMatrix (ch : ShapeOrderClsShapeData s r φ) (w : FinitePlace F) : φ :=
  ch.cls (d.κ₁ w) fun j => epsilonFinSumFinEquiv w.1 (d.matrixAux_173 ch (d.κ₁ w) j)
end NumFieldMatrixInfinitePlaceData
end Arithmetic.FixedDegree
end
end

/- P.M09920 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
namespace Arithmetic.FixedDegree
/-- 由aEqInlInr推出该结论。 -/
theorem submodValuePos : CardCondLenCondCond_4 :=
  matrixDetEqZeroOfColumnEqZero aEqInlInr aEqInfinitePlace submodAux_233
      valuePos_47
    hkkLinearIndependent univHm hclosureHoValuePos
end Arithmetic.FixedDegree
end
