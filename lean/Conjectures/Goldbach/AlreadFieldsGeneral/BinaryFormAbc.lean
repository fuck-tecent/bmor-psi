import Conjectures.Goldbach.AlreadFieldsGeneral.GeneralPosition
import Conjectures.Goldbach.AlreadFieldsGeneral.TowerStepDistances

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

/- P.M66040 -/
/- 比较多项式值的素因子与判别式常数。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.modularCard IsDedekindDomain
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex)
section Target
variable {F : Type} [Field F] [NumberField F]
/-- 取rangeCoeff为eval ![a, b] G。 -/
def rangeCoeff {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (a b : R) : R := eval ![a, b] G
/-- 以求和定义该量。 -/
def heightOneSpectrumIntValuation (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : v.intValuation (rangeCoeff G a b) < max (v.intValuation a) (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F
end Target
/-- 取IhCases为Fin 9 ⊕ Fin (r ^ 2 + 1)。 -/
abbrev IhCases (r : ℕ) : Type := Fin 9 ⊕ Fin (r ^ 2 + 1)
namespace IhCases
variable {r : ℕ}
/-- 取polynomialMvPoly_4为.inl 0。 -/
abbrev polynomialMvPoly_4 : IhCases r := .inl 0
/-- 取valuationEqSubring为.inl 1。 -/
abbrev valuationEqSubring : IhCases r := .inl 1
/-- 取beta为.inl 2。 -/
abbrev beta : IhCases r := .inl 2
/-- 取sEval为.inl 3。 -/
abbrev sEval : IhCases r := .inl 3
/-- 取inlInr_9为.inl 7。 -/
abbrev inlInr_9 : IhCases r := .inl 7
/-- 取inlInr_12为.inl 8。 -/
abbrev inlInr_12 : IhCases r := .inl 8
end IhCases
/-- 取totalDegreeNatDegree为2 * submAux_26 m * (l + s)。 -/
def totalDegreeNatDegree (s l m : ℕ) : ℕ := 2 * submAux_26 m * (l + s)
/-- 由submAux_26构造submAux_77。 -/
def submAux_77 (s l m : ℕ) : ℕ := submAux_26 m * (l - (2 * s + 1))
/-- 由submAux_26构造submAux_99。 -/
def submAux_99 (r s l m : ℕ) : ℕ := submAux_26 m * ((r - 1) * l - (s + 1) * r)
/-- 由totalDegreeNatDegree构造submMaxBeta_4。 -/
def submMaxBeta_4 (s l m : ℕ) : ℕ := (m + 1) * totalDegreeNatDegree s l m
/-- 取submMaxBeta_2为4 * q * (m + 1)。 -/
def submMaxBeta_2 (q m : ℕ) : ℕ := 4 * q * (m + 1)
/-- 由submMaxBeta_2构造submMaxBeta。 -/
def submMaxBeta (q s l m : ℕ) : ℕ := submMaxBeta_2 q m * submAux_77 s l m
/-- 取submMaxBeta_5为submMaxBeta q s l m + κ + 1。 -/
def submMaxBeta_5 (q s l m κ : ℕ) : ℕ := submMaxBeta q s l m + κ + 1
/-- 定义submMaxBeta_3的取值规则。 -/
def submMaxBeta_3 (d q s l m κ : ℕ) : ℕ → ℕ
  | 0 => submAux_77 s l m
  | j + 1 => (8 * d) ^ (j + 1) * submMaxBeta_5 q s l m κ
/-- 由比值定义maxBeta。 -/
def maxBeta (q r : ℕ) (τ : IhCases r → ℝ) : ℝ :=
  max (τ IhCases.polynomialMvPoly_4) (max (τ IhCases.valuationEqSubring) ((r * τ IhCases.beta + τ IhCases.sEval) / q))
/-- 定义inlAux_4的取值规则。 -/
def inlAux_4 (d q r s l m κ : ℕ) (τ : IhCases r → ℝ) : ℕ → ℝ
  | 0 => d * ((submMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submAux_99 r s l m * τ IhCases.beta)
  | j + 1 => (d * (submMaxBeta q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1),
               (submMaxBeta_3 d q s l m κ (i + 1) : ℝ)) *
      maxBeta q r τ
/-- 用幂运算定义cardAux。 -/
def cardAux (d q r s l m κ : ℕ) : ℕ :=
  100 * d * q * r ^ 4 * (submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 d q s l m κ (d + 1))
section SpacePtsCondCond
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)
/-- 用幂运算定义finrankEqDep。 -/
def finrankEqDep (θ : WittVector p K) (e : ℕ) : Pt p (Fin 2) (psIdl K (depA 3 (m + 1))) :=
  ![aevalId p (depA 3 (m + 1)) K 0,
    WittVector.map (C : K →+* psIdl K (depA 3 (m + 1))) θ * aevalId p (depA 3 (m + 1)) K 0 +
      aevalId p (depA 3 (m + 1)) K 1 ^ e * aevalId p (depA 3 (m + 1)) K 2]
/-- 用下确界定义submAux_85。 -/
def submAux_85 (θ : WittVector p K) (e : ℕ) (g : ℝ) : Submodule K (psIdl K (depA 2 (m + 1))) :=
  ⨅ I : ProjH (depA 2 (m + 1)), (sm101 p K m (g - (e + m + 1) * idlEqP p 1 I)).comap
    ((ev K _ (finrankEqDep p K m θ e)).toLinearMap ∘ₗ D p K I)
/-- 用下确界定义submAux_78。 -/
def submAux_78 {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ) :
    Submodule K (psIdl K (depA 2 (m + 1))) :=
  smDep p _ K 1 (2 * (T * (l + s))) ⊓
    ⨅ (v : Fin q) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r),
        submAux_85 p K m (θ v) e (T * ((e - 1) * l - s * e))
/-- 由Submodule.span构造submAux_143。 -/
def submAux_143 {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s δ : ℝ) :
    Submodule K (psIdl K (depA 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ submAux_78 p K m θ r l T s, ∃ A ∈ smDep p _ K 1 δ, x = P * A}
end SpacePtsCondCond
/-- 要求所需的h存在。 -/
def PrimeInfiniteCond_2 (q s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p]
      (θ : Fin q → WittVector p K) (r : ℕ),
    Function.Injective (fun v => (θ v).coeff 0) → r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      grpOver p _ K h ∈ submAux_143 p K m θ r l (8 * (m + 1) ^ 2 : ℕ) s δ
/-- 要求PrimeInfiniteCond_2。 -/
def IhCasesCond (q s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ) : Prop := ∀ l, PrimeInfiniteCond_2 q s l (memSupportIffCoeffSum l) (kf l)
end Arithmetic.HomogSquarefreeCond
end
end
end

/- P.M69152 -/
/- 控制二元齐次式的平移、取模和候选消失阶。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.modularCard
/-- 取polynomialAux_7为aeval ![1, Polynomial.X] G。 -/
def polynomialAux_7 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R :=
  aeval ![1, Polynomial.X] G
/-- 要求所需的θ存在。 -/
def PrimeMvPolyCond_16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (G : MvPolynomial (Fin 2)
      (WittVector p (ResGeo.PFC p))), 1 ≤ q →
    G.IsHomogeneous q → IsUnit (rangeCoeff G 0 1) →
    ∀ (wittVectorSubfield_16 : WittVector p (ResGeo.PFC p)) (u w : Polynomial (WittVector p (ResGeo.PFC p))),
        IsUnit wittVectorSubfield_16 →
      u * polynomialAux_7 G + w * Polynomial.derivative (polynomialAux_7 G) = Polynomial.C wittVectorSubfield_16 →
      ∃ θ : Fin q → WittVector p (ResGeo.PFC p), Function.Injective (fun v => (θ v).coeff 0) ∧
        G = C (rangeCoeff G 0 1) * ∏ v, (X 1 - C (θ v) * X 0)
end Arithmetic.HomogSquarefreeCond
end
end
end

/- P.M70210 -/
/- 控制二元齐次式的平移、取模和候选消失阶。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.modularCard
/-- 取maxCandidateOrder为6 * q * (t + 1)。 -/
def maxCandidateOrder (q t : ℕ) : ℕ := 6 * q * (t + 1)
/-- 定义cardMaxCandidateOrder的取值规则。 -/
def cardMaxCandidateOrder (s q t : ℕ) : ℕ := 6 * (t + 1) * (q + 1) * (s + 1)
/-- 由cardAux构造arithAbelianHeights_8。 -/
def arithAbelianHeights_8 (s m κ d q t : ℕ) : ℕ := cardAux d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ
/-- 按条件分段定义betaAux。 -/
def betaAux (q r : ℕ) (h o A J : ℝ) (w : IhCases r → ℝ) (x : IhCases r) : ℝ :=
  if x = IhCases.polynomialMvPoly_4 ∨ x = IhCases.valuationEqSubring then (h + o) / J
  else if x = IhCases.beta then (q * h - A + o) / (r * J)
  else if x = IhCases.sEval then (A + o) / J else w x
/-- 由submMaxBeta_2构造arithAux_25。 -/
def arithAux_25 (d q m : ℕ) (h : ℝ) : ℝ := 10 * d * (2 * submMaxBeta_2 q m + 9 * d * q) * h
/-- 要求乘积非负。 -/
def MaxCandidateOrderInlCond : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A N : ℝ) (w : IhCases (maxCandidateOrder q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
    (3 * submMaxBeta q s (cardMaxCandidateOrder s q t) m + 8 * d) * o ≤ h → 0 ≤ A → A ≤ q * h + o → N ≤
        (q - 2 - 1 / (t + 1 : ℝ)) * h →
    0 ≤ inlAux_4 d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ
        (betaAux q (maxCandidateOrder q t) h o A (arithAux_25 d q m h) w) 0 ∧
    inlAux_4 d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ
        (betaAux q (maxCandidateOrder q t) h o A (arithAux_25 d q m h) w) 0 +
        1 / (arithAbelianHeights_8 s m κ d q t : ℝ) ≤
      submAux_77 s (cardMaxCandidateOrder s q t) m *
        (d * (submMaxBeta_2 q m * (h - o) + (1 - 2 / (maxCandidateOrder q t : ℝ)) * A - N - o) / arithAux_25 d q m h)
/-- 要求乘积非负。 -/
def MaxCandidateOrderInlCond_2 : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A : ℝ) (w : IhCases (maxCandidateOrder q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
      8 * d * o ≤ h →
    0 ≤ A → A ≤ q * h + o → ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ inlAux_4 d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ
          (betaAux q (maxCandidateOrder q t) h o A (arithAux_25 d q m h) w) j ∧
      inlAux_4 d q (maxCandidateOrder q t) s (cardMaxCandidateOrder s q t) m κ
          (betaAux q (maxCandidateOrder q t) h o A (arithAux_25 d q m h) w) j +
          1 / (arithAbelianHeights_8 s m κ d q t : ℝ) ≤
        submMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ j * (d * (h - o) / arithAux_25 d q m h)
/-- 要求submMaxBeta_3等条件同时成立。 -/
def CardMaxCandidateOrderCond : Prop :=
  ∀ s m κ d q t : ℕ, 1 ≤ d → 3 ≤ q →
    (∀ j ≤ d, submMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ j ≤ arithAbelianHeights_8 s m κ d q t) ∧
    Fintype.card (IhCases (maxCandidateOrder q t)) ≤ arithAbelianHeights_8 s m κ d q t ∧ 5 ≤ arithAbelianHeights_8 s m κ d q t ∧ d + 1 ≤
        arithAbelianHeights_8 s m κ d q t ∧
    m + 1 ≤ arithAbelianHeights_8 s m κ d q t ∧ q + (maxCandidateOrder q t) ^ 4 + submMaxBeta_2 q m + 1 ≤ arithAbelianHeights_8 s m κ d q t ∧
    2 ≤ maxCandidateOrder q t ∧ 5 * s + 2 ≤ cardMaxCandidateOrder s q t ∧
    10 * d * (2 * submMaxBeta_2 q m + 9 * d * q) ≤ arithAbelianHeights_8 s m κ d q t
end Arithmetic.HomogSquarefreeCond
end
end
end

/- P.M10167 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.HomogSquarefreeCond
/-- 逐点定义arithAux_2。 -/
abbrev arithAux_2 (r m : ℕ) : IhCases r → ℕ := fun _ => m + 1
/-- 由iterateFrobenius构造residualPow。 -/
def residualPow (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) : WittVector p K →+* K :=
  (iterateFrobenius K p m).comp (WittVector.constantCoeff)
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)
/-- 逐点定义aevalAevalEq。 -/
def aevalAevalEq (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) :
    Pt p (Fin 5) (psIdl K (arithAux_2 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* psIdl K (arithAux_2 r m))) (aevalId p (arithAux_2 r m) K) (ρ j)
end
section SubgroupCoreCondCond
variable (K : Type) [Field K] (d r : ℕ)
/-- 由aeval构造mvPolyAux_63。 -/
def mvPolyAux_63 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    MvPolynomial (IhCases r × Fin d) K :=
  aeval ![X (IhCases.polynomialMvPoly_4, i), X (IhCases.valuationEqSubring, i)] (h i)
/-- 由IhCases.inlInr_9构造mvPolyAux_157。 -/
def mvPolyAux_157 (c : K) (i : Fin d) : MvPolynomial (IhCases r × Fin d) K :=
  X (IhCases.inlInr_9, i) * X (IhCases.polynomialMvPoly_4, i) + X (IhCases.inlInr_12, i) * X (IhCases.valuationEqSubring, i) - C c
end SubgroupCoreCondCond
end Arithmetic.HomogSquarefreeCond.AlgA
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.HomogSquarefreeCond
/-- 逐点定义depAux_2。 -/
def depAux_2 (p : ℕ) {ι : Type} (dep : ι → ℕ) : inrE dep → ℕ := fun v => p ^ v.1.2
/-- 以求和定义supportFilter。 -/
def supportFilter (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S] (m : ℕ)
    (P : psIdl K (depA 2 (m + 1))) (x e : Pt p (Fin 2) S) : S :=
  ∑ I ∈ (isRelBind p (depA 2 (m + 1)) K P).support.filter (fun I => idlEqP p 1 I < 1),
    ev K (depA 2 (m + 1)) x (D p K I P) * ev K (depA 2 (m + 1)) e (monomial I 1)
/-- 要求属于submAux_78。 -/
def PrimeWittVectorCond_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (R : ℕ)
      (l T s : ℝ)
    (P : psIdl K (depA 2 (m + 1))) (N : ℕ), P ∈ submAux_78 p K m θ R l T s →
    weightedHomogeneousComponent (depAux_2 p (depA 2 (m + 1))) N P ∈ submAux_78 p K m θ R l T s
/-- 要求乘积恒等式。 -/
def PrimeDepCond_22 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) (S : Type) [CommRing S]
      [Algebra K S]
    (x : Pt p ι S) (c : S) (N : ℕ) (P : psIdl K dep), P.IsWeightedHomogeneous (depAux_2 p dep) N →
    ev K dep (fun l => WittVector.teichmuller p c * x l) P = c ^ N * ev K dep x P
/-- 要求所需的w存在。 -/
def PrimeCharPCond_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type} (dep : ι → ℕ) (m : ℕ)
    (y : WittVector p (psIdl K dep)), ∃ w : WittVector p (psIdl K dep),
    WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
    (∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) →
      (∀ j ≤ m, y.coeff j ∈ smDep p dep K ω (lam * p ^ j / p ^ m)) →
      ∀ j ≤ m, w.coeff j ∈ smDep p dep K ω (m * lam * p ^ j / p ^ m)) ∧
    ∀ u : inrE dep, (∀ j ≤ m, u ∉ (y.coeff j).vars) → ∀ j ≤ m, u ∉ (w.coeff j).vars
/-- 要求WittVector等条件同时成立。 -/
def PrimeDepCond : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ),
      (∀ l, 0 ≤ ω l) →
    (∀ (x y : WittVector p (psIdl K dep)) (lam mu : ℝ), 0 ≤ lam → 0 ≤ mu →
      (∀ j ≤ m, x.coeff j ∈ smDep p dep K ω (lam * p ^ j / p ^ m)) →
      (∀ j ≤ m, y.coeff j ∈ smDep p dep K ω (mu * p ^ j / p ^ m)) → ∀ j ≤ m,
        (x * y).coeff j ∈ smDep p dep K ω ((lam + mu) * p ^ j / p ^ m) ∧
        (x + y).coeff j ∈ smDep p dep K ω (max lam mu * p ^ j / p ^ m) ∧
        (x - y).coeff j ∈ smDep p dep K ω (max lam mu * p ^ j / p ^ m)) ∧
    (∀ (c : psIdl K dep) (lam : ℝ), 0 ≤ lam → c ∈ smDep p dep K ω (lam / p ^ m) →
      ∀ j ≤ m, (WittVector.teichmuller p c).coeff j ∈ smDep p dep K ω (lam * p ^ j / p ^ m)) ∧
    (∀ (c : WittVector p K) (j : ℕ), (WittVector.map (C : K →+* psIdl K dep) c).coeff j ∈ smDep p dep
        K ω 0) ∧
    ∀ l, dep l = m + 1 → ∀ j ≤ m, (aevalId p dep K l).coeff j ∈ smDep p dep K ω (ω l * p ^ j / p ^ m)
/-- 要求属于smDep。 -/
def PrimeDepCond_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ) (n : ℕ)
    (x : Pt p (Fin n) (psIdl K dep)) (Λ D' : ℝ) (Q : psIdl K (depA n (m + 1))), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ smDep p dep K ω (Λ * p ^ j / p ^ m)) → Q ∈ smDep p _ K 1 D' →
    ev K (depA n (m + 1)) x Q ∈ smDep p dep K ω (Λ * D')
/-- 要求属于smDep。 -/
def PrimeDepCond_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ)
    (P : psIdl K (depA 2 (m + 1))) (x e : Pt p (Fin 2) (psIdl K dep)) (Λ D' : ℝ), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ smDep p dep K ω (Λ * p ^ j / p ^ m) ∧
      (e i).coeff j ∈ smDep p dep K ω (Λ * p ^ j / p ^ m)) →
    P ∈ smDep p _ K 1 D' → supportFilter p K m P x e ∈ smDep p dep K ω (Λ * D')
end Arithmetic.HomogSquarefreeCond.AlgA
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.HomogSquarefreeCond
/-- 要求所需的Q₁存在。 -/
def MvPolyHomogCond_16 : Prop :=
  ∀ (K : Type) [Field K] (d r : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ)
      (c : K) (i : Fin d),
    h i ≠ 0 → (h i).IsHomogeneous (δ i) → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (IhCases r × Fin d) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ i ∧ Q₃.totalDegree ≤ 2 * G + δ i ∧
      C c ^ G * X (IhCases.polynomialMvPoly_4, i) ^ δ i =
        mvPolyAux_63 K d r h i * Q₁ + X (IhCases.polynomialMvPoly_4, i) ^ G * Q₂ + mvPolyAux_157 K d r c i * Q₃
end Arithmetic.HomogSquarefreeCond.AlgA
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.HomogSquarefreeCond
/-- 由比值定义cardAux_10。 -/
def cardAux_10 (q r s l m κ : ℕ) : ℕ := cardAux 1 q r s l m κ / 16
end Arithmetic.HomogSquarefreeCond.AlgA
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.AlgA
open APF APF.PPM.WCP MvPolynomial
namespace PrimeDepCond_9
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}
/-- 由depIffSupp.2推出属于smDep。 -/
theorem qMemDep {γ γ' : ℝ} (h : γ ≤ γ') {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω γ) :
    Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 用归纳法证明属于smDep。 -/
theorem prodMemDep_3 {σ : Type} (s : Finset σ) (f : σ → psIdl K dep) (a : σ → ℕ) (c : σ → ℝ)
    (hf : ∀ v ∈ s, f v ∈ smDep p dep K ω (c v)) :
    ∏ v ∈ s, f v ^ a v ∈ smDep p dep K ω (∑ v ∈ s, (a v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using powDep (p := p) (ω := ω) (γ := 0) (Q := (0 : psIdl K dep)) (zero_mem _) 0
  | insert v s hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact mulDep (powDep (hf v (Finset.mem_insert_self v s)) _)
      (ih fun w hw => hf w (Finset.mem_insert_of_mem hw))
/-- 改写后证明natBd恒等式。 -/
theorem powEq_266 {n m : ℕ} (v : inrE (depA n (m + 1))) : natBd p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [natBd]
  simp only [depA]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
/-- 化简后证明idlEqP恒等式。 -/
theorem supportEq_11 {n m : ℕ} (a : ProjH (depA n (m + 1))) :
    idlEqP p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, powEq_266]
end PrimeDepCond_9
open PrimeDepCond_9 in
/-- 整理多项式得PrimeDepCond_9。 -/
theorem depAsSum : PrimeDepCond_9 := by
  intro p _ K _ ι dep m ω n x Λ D' Q hΛ _ hx hQ
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def, Finsupp.prod]
  refine Submodule.smul_mem _ _ (qMemDep ?_ (prodMemDep_3 a.support
    (fun v => (x v.1.1).coeff v.1.2) a (fun v => Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m)
    fun v _ => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)))
  calc ∑ v ∈ a.support, (a v : ℝ) * (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) = Λ * idlEqP p 1 a := by
        rw [supportEq_11, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ Λ * D' := mul_le_mul_of_nonneg_left (depIffSupp.1 hQ a ha) hΛ
end Arithmetic.HomogSquarefreeCond.AlgA
end
end
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.AlgA
open APF APF.PPM.WCP MvPolynomial
namespace PrimeDepCond_3
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}
/-- 由depIffSupp.2推出属于smDep。 -/
theorem qMemDep2 {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω γ) :
    Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans hγ
/-- 清分母后证明idlEqP恒等式。 -/
theorem finsuppEqPow_8 (m : ℕ) (v : inrE (depA 2 (m + 1))) (k : ℕ) :
    idlEqP p 1 (Finsupp.single v k) = k * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, natBd]
  congr 1
  simp only [depA, pow_succ]
  field_simp
/-- 用归纳法证明属于smDep。 -/
theorem depMemFinsupp (m : ℕ) (x : Pt p (Fin 2) (psIdl K dep)) (Λ : ℝ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ smDep p dep K ω (Λ * p ^ j / p ^ m))
    (a : ProjH (depA 2 (m + 1))) :
    ev K (depA 2 (m + 1)) x (monomial a 1) ∈ smDep p dep K ω (Λ * idlEqP p 1 a) := by
  induction a using Finsupp.induction with
  | zero =>
    have h := powDep (Submodule.zero_mem (smDep p dep K ω 0)) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    rw [monomial_zero', C_1, map_one, idlEqP, map_zero, mul_zero]
    exact h
  | single_add v k a _ _ ih =>
    have hvAux : ev K (depA 2 (m + 1)) x (X v) ∈ smDep p dep K ω (Λ * p ^ v.1.2 / p ^ m) := by
      rw [ev, aeval_X]
      exact hx _ _ (Nat.lt_succ_iff.1 v.2)
    have h := mulDep (powDep hvAux k) ih
    rw [← mul_one (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow]
    rw [mLeAdd, finsuppEqPow_8]
    refine qMemDep2 (le_of_eq ?_) h
    ring
/-- 改写后证明属于smDep。 -/
theorem evalMemCard (m : ℕ) (x : Pt p (Fin 2) (psIdl K dep)) (Λ δ : ℝ) (hΛ : 0 ≤ Λ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ smDep p dep K ω (Λ * p ^ j / p ^ m))
    (Q : psIdl K (depA 2 (m + 1)))
    (hQ : Q ∈ smDep p _ K 1 δ) : ev K (depA 2 (m + 1)) x Q ∈ smDep p dep K ω (Λ * δ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _
    (qMemDep2 (mul_le_mul_of_nonneg_left (depIffSupp.1 hQ a ha) hΛ) (depMemFinsupp m x Λ hx a))
end PrimeDepCond_3
open PrimeDepCond_3 in
/-- 改写后证明PrimeDepCond_3。 -/
theorem depSubm : PrimeDepCond_3 := by
  intro p _ K _ ι dep m ω P x e Λ D' hΛ _ hxe hP
  refine Submodule.sum_mem _ fun I _ => ?_
  have h := mulDep
    (evalMemCard m x Λ _ hΛ (fun i j hj => (hxe i j hj).1) _ (depMem I hP))
    (evalMemCard m e Λ _ hΛ (fun i j hj => (hxe i j hj).2) (monomial I 1)
      (depIffSupp.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]))
  rw [← mul_add, sub_add_cancel] at h
  exact h
end Arithmetic.HomogSquarefreeCond.AlgA
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.AlgA
open APF APF.PPM.WCP MvPolynomial
namespace PrimeDepCond_22
variable (p : ℕ) [Fact p.Prime]
/-- 整理多项式得乘积恒等式。 -/
theorem wittVectorEq_82 :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℚ) * WittVector.mk p
        (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial (Option ℕ) ℚ)).1
  ext1 n
  simp only [WittVector.ghostMap_apply, map_mul, WittVector.ghostComponent_teichmuller]
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, WittVector.coeff_mk,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hinAux : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hinAux]
  ring
/-- 用外延性验证乘积恒等式。 -/
theorem wittVectorEq_100 :
    WittVector.teichmuller p (X none : MvPolynomial (Option ℕ) ℤ) * WittVector.mk p
        (fun i => X (some i)) =
      WittVector.mk p (fun i => X none ^ p ^ i * X (some i)) := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  have hm : ∀ g : ℕ → MvPolynomial (Option ℕ) ℤ,
      WittVector.map (MvPolynomial.map (Int.castRingHom ℚ))
      (WittVector.mk p g) = WittVector.mk p fun i =>
          MvPolynomial.map (Int.castRingHom ℚ) (g i) := by
    intro g; ext i; simp [WittVector.map_coeff]
  rw [map_mul, WittVector.map_teichmuller, map_X, hm, hm]
  simpa using wittVectorEq_82 p
/-- 用外延性验证系数恒等式。 -/
theorem wittVectorEqCoeff_29 {S : Type} [CommRing S] (c : S) (y : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p c * y).coeff j = c ^ p ^ j * y.coeff j := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S := eval₂Hom (Int.castRingHom S) fun o => o.elim c y.coeff
  have hy : WittVector.map f (WittVector.mk p fun i => X (some i)) = y := by
    ext i; simp [f, WittVector.map_coeff]
  have h := congrArg (fun z => (WittVector.map f z).coeff j) (wittVectorEq_100 p)
  simp only [map_mul, WittVector.map_teichmuller, hy] at h
  simpa [f, WittVector.map_coeff] using h
/-- 整理多项式得求值恒等式。 -/
theorem aevalEq_134 {σ K S : Type} [CommRing K] [CommRing S]
    [Algebra K S]
    (w : σ → ℕ) (g : σ → S) (c : S) {N : ℕ} {P : MvPolynomial σ K}
    (hP : P.IsWeightedHomogeneous w N) :
    aeval (fun v => c ^ w v * g v) P = c ^ N * aeval g P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = N := hP (mem_support_iff.mp hd)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.sum, smul_eq_mul]
  simp only [mul_comm (w _) (d _)]
  ring
end PrimeDepCond_22
open PrimeDepCond_22 in
/-- 逐点验证PrimeDepCond_22。 -/
theorem depAevalEq_2 : PrimeDepCond_22 := by
  intro p _ K _ ι dep S _ _ x c N P hP
  have h := aevalEq_134 (depAux_2 p dep)
      (fun v : inrE dep => (x v.1.1).coeff v.1.2) c hP
  simp only [ev, depAux_2] at h ⊢
  have hf : (fun v : inrE dep => (WittVector.teichmuller p c * x v.1.1).coeff v.1.2) =
      fun v => c ^ p ^ v.1.2 * (x v.1.1).coeff v.1.2 :=
    funext fun v => wittVectorEqCoeff_29 p c (x v.1.1) v.1.2
  rw [hf]
  exact h
end Arithmetic.HomogSquarefreeCond.AlgA
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.HomogSquarefreeCond
namespace CardPrimeCond_6
/-- 改写后证明属于smDep。 -/
theorem grpOverMemSubmDep_3 {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}
    (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K] (f : MvPolynomial ι K) {n : ℕ}
    (hf : f.totalDegree ≤ n) :
    grpOver p dep K f ∈ smDep p dep K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine depIffSupp.2 fun b hb => ?_
  rw [depIffSupp2.1 (grpDep (p := p) h0 (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)
end CardPrimeCond_6
end Arithmetic.HomogSquarefreeCond.AlgA
end
end
end

/- P.M04477 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.AlgA
open APF APF.PPM.WCP MvPolynomial
namespace PrimeDepCond
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}
/-- 由depIffSupp.2推出属于smDep。 -/
theorem depBound {γ γ' : ℝ} (h : γ ≤ γ') {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω γ) :
    Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 改写后证明属于smDep。 -/
theorem depMembership_5 (c : K) : (C c : psIdl K dep) ∈ smDep p dep K ω 0 := by
  classical
  refine depIffSupp.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : inrE dep => ω v.1.1 * natBd p v)).le
  · exact absurd rfl ha
/-- 用归纳法证明属于smDep。 -/
theorem prodMemDep_3 {σ : Type} (s : Finset σ) (f : σ → psIdl K dep) (e : σ → ℕ) (c : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ smDep p dep K ω (c v)) : ∏ v ∈ s,
        f v ^ e v ∈ smDep p dep K ω (∑ v ∈ s, (e v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_5 (p := p) (dep := dep) (ω := ω) (1 : K)
  | insert v s hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact mulDep (powDep (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun u hu => h u (Finset.mem_insert_of_mem hu))
/-- 改写后证明属于smDep。 -/
theorem aevalMemDep {σ : Type} (P : MvPolynomial σ ℤ) (f : σ → psIdl K dep) (c : σ → ℝ) (γ : ℝ)
    (hf : ∀ v ∈ P.vars, f v ∈ smDep p dep K ω (c v))
    (hP : ∀ a ∈ P.support, ∑ v ∈ a.support, (a v : ℝ) * c v ≤ γ) : aeval f P ∈ smDep p dep K ω γ := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem (depBound (hP a ha) (prodMemDep_3 _ _ _ _ fun v hvAux => hf v ?_)) _
  exact (mem_vars_iff_mem_support v).2 ⟨a, ha, hvAux⟩
/-- 改写后证明Finsupp.weight恒等式。 -/
theorem finsupp2 {σ : Type} (w : σ → ℕ) (a : σ →₀ ℕ) :
    (Finsupp.weight w a : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  push_cast
  simp [smul_eq_mul]
/-- 化简后证明属于smDep。 -/
theorem wittVectorMemDep_3 (m j : ℕ) (hj : j ≤ m) (φ : MvPolynomial (Fin 2 × ℕ) ℤ)
    (hφ : φ.vars ⊆ Finset.univ ×ˢ Finset.range (j + 1)) (x y : WittVector p (psIdl K dep))
    (lam mu γ : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ smDep p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ smDep p dep K ω (mu * p ^ i / p ^ m))
    (hγ : ∀ a ∈ φ.support,
      ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤ γ) :
    WittVector.peval φ ![x.coeff, y.coeff] ∈ smDep p dep K ω γ := by
  refine aevalMemDep φ _ _ γ (fun v hvAux => ?_) hγ
  obtain ⟨b, i⟩ := v
  have hi : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1
      (Finset.mem_product.1 (hφ hvAux)).2)).trans hj
  fin_cases b
  · simpa using hx i hi
  · simpa using hy i hi
omit [Fact p.Prime] in
/-- 整理多项式得属于a.support。 -/
theorem supportEqFinsupp_5 (δ ε : ℕ) (a : Fin 2 × ℕ →₀ ℕ) :
    ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then δ else ε : ℕ) : ℝ) * (p : ℝ) ^ v.2) =
      (Finsupp.weight (Arithmetic.submoduleMatrix.ExplicitInequalitiesCore.Loc.arithAllDegreesForm_10 p δ ε) a : ℝ) := by
  rw [finsupp2]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Arithmetic.submoduleMatrix.ExplicitInequalitiesCore.Loc.arithAllDegreesForm_10]
  push_cast
  ring
/-- 改写后证明WittVector.wittSub。 -/
theorem isWeightedHomogeneousArith_2 (n : ℕ) :
    IsWeightedHomogeneous (Arithmetic.submoduleMatrix.ExplicitInequalitiesCore.Loc.arithAllDegreesForm_10 p 1 1) (WittVector.wittSub p n)
        (1 * p ^ n) := by
  refine Arithmetic.submoduleMatrix.ExplicitInequalitiesCore.Loc.isWeightedHomogeneous_4 p
      (Arithmetic.submoduleMatrix.ExplicitInequalitiesCore.Loc.arithAllDegreesForm_10 p 1 1) 1
    (WittVector.wittSub p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) - rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 - X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_sub, bind₁_X_right, bind₁_X_right]
  · have h0 := Arithmetic.submoduleMatrix.ExplicitInequalitiesCore.Loc.isWeightedHomogeneousEqPow p 1 1 0 n
    have h1 := Arithmetic.submoduleMatrix.ExplicitInequalitiesCore.Loc.isWeightedHomogeneousEqPow p 1 1 1 n
    rw [ite_self] at h0 h1
    exact (mem_weightedHomogeneousSubmodule ℤ _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h0)
          ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h1))
omit [Fact p.Prime] in
/-- 整理多项式得属于a.support。 -/
theorem supportLeMax (m j : ℕ) (a : Fin 2 × ℕ →₀ ℕ)
    (h : Finsupp.weight (Arithmetic.submoduleMatrix.ExplicitInequalitiesCore.Loc.arithAllDegreesForm_10 p 1 1) a = 1 * p ^ j) (lam mu : ℝ) :
    ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤
      max lam mu * p ^ j / p ^ m := by
  have e := supportEqFinsupp_5 (p := p) 1 1 a
  rw [h] at e
  calc ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m)
      ≤ ∑ v ∈ a.support, (a v : ℝ) * (max lam mu / p ^ m *
          (((if v.1 = 0 then 1 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2)) := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hq : (0 : ℝ) ≤ (p : ℝ) ^ v.2 / (p : ℝ) ^ m := by positivity
        rw [ite_self, Nat.cast_one, one_mul, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
        split_ifs
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hq
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hq
    _ = max lam mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 1 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = max lam mu * p ^ j / p ^ m := by
        rw [e]
        push_cast
        ring
/-- 整理多项式得属于smDep。 -/
theorem coeffMemDep_5 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (psIdl K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ smDep p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ smDep p dep K ω (mu * p ^ i / p ^ m)) :
    (x * y).coeff j ∈ smDep p dep K ω ((lam + mu) * p ^ j / p ^ m) := by
  rw [WittVector.mul_coeff]
  refine wittVectorMemDep_3 m j hj _ (WittVector.wittMul_vars p j) x y lam mu _ hx hy fun a ha =>
      le_of_eq ?_
  have e0 := supportEqFinsupp_5 (p := p) 1 0 a
  have e1 := supportEqFinsupp_5 (p := p) 0 1 a
  rw [Arithmetic.submoduleMatrix.ExplicitInequalitiesCore.Loc.isWeightedHomogeneousWittVector p 1 0 j (mem_support_iff.1 ha)] at e0
  rw [Arithmetic.submoduleMatrix.ExplicitInequalitiesCore.Loc.isWeightedHomogeneousWittVector p 0 1 j (mem_support_iff.1 ha)] at e1
  have hsplit : ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) =
      lam / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 1 else 0 : ℕ) : ℝ) * (p : ℝ) ^ v.2) +
      mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 0 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> push_cast <;> ring
  rw [hsplit, e0, e1]
  push_cast
  ring
/-- 改写后证明属于smDep。 -/
theorem coeffMemDep_8 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (psIdl K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ smDep p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ smDep p dep K ω (mu * p ^ i / p ^ m)) :
    (x + y).coeff j ∈ smDep p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.add_coeff]
  exact wittVectorMemDep_3 m j hj _ (WittVector.wittAdd_vars p j) x y lam mu _ hx hy fun a ha =>
    supportLeMax m j a (Arithmetic.submoduleMatrix.ExplicitInequalitiesCore.Loc.isWeightedHomogeneousWittVector_2 p 1 j
        (mem_support_iff.1 ha)) lam mu
/-- 改写后证明属于smDep。 -/
theorem coeffMemDep_9 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (psIdl K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ smDep p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ smDep p dep K ω (mu * p ^ i / p ^ m)) :
    (x - y).coeff j ∈ smDep p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.sub_coeff]
  exact wittVectorMemDep_3 m j hj _ (WittVector.wittSub_vars p j) x y lam mu _ hx hy fun a ha =>
    supportLeMax m j a (isWeightedHomogeneousArith_2 j (mem_support_iff.1 ha)) lam mu
/-- 改写后证明属于smDep。 -/
theorem wittVectorMemDep (m : ℕ) (c : psIdl K dep) (lam : ℝ) (hc : c ∈ smDep p dep K ω (lam / p ^ m))
    (j : ℕ) :
    (WittVector.teichmuller p c).coeff j ∈ smDep p dep K ω (lam * p ^ j / p ^ m) := by
  cases j with
  | zero => simpa using hc
  | succ j =>
    rw [WittVector.teichmuller_coeff_pos p c (j + 1) (Nat.succ_pos j)]
    exact Submodule.zero_mem _
/-- 改写后证明属于smDep。 -/
theorem wittVectorMemDep_2 (c : WittVector p K) (j : ℕ) :
    (WittVector.map (C : K →+* psIdl K dep) c).coeff j ∈ smDep p dep K ω 0 := by
  rw [WittVector.map_coeff]
  exact depMembership_5 _
/-- 改写后证明属于smDep。 -/
theorem depMembership_6 (v : inrE dep) : (X v : psIdl K dep) ∈ smDep p dep K ω (ω v.1.1 * natBd p v) := by
  classical
  refine depIffSupp.2 fun a ha => le_of_eq ?_
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  swap
  · exact absurd rfl ha
  subst h
  simp [idlEqP, Finsupp.weight_apply]
/-- 由整数约束推出属于smDep。 -/
theorem aevalEqMemDep (m : ℕ) (l : ι) (hl : dep l = m + 1) (j : ℕ) (hj : j ≤ m) :
    (aevalId p dep K l).coeff j ∈ smDep p dep K ω (ω l * p ^ j / p ^ m) := by
  have hjl : j < dep l := by omega
  have hcoeff : (aevalId p dep K l).coeff j = (X ⟨(l, j), hjl⟩ : psIdl K dep) := by
    simp only [aevalId, WittVector.coeff_mk, hjl, ↓reduceDIte]
  rw [hcoeff]
  refine depBound (le_of_eq ?_) (depMembership_6 _)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  change ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l) = _
  rw [hl, pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]
end PrimeDepCond
open PrimeDepCond in
/-- 由dep推出PrimeDepCond。 -/
theorem depLam : PrimeDepCond := by
  intro p _ K _ ι dep m ω _
  exact ⟨fun x y lam mu _ _ hx hy j hj =>
      ⟨coeffMemDep_5 m j hj x y lam mu hx hy, coeffMemDep_8 m j hj x y lam mu hx hy,
        coeffMemDep_9 m j hj x y lam mu hx hy⟩,
    fun c lam _ hc j _ => wittVectorMemDep m c lam hc j,
    fun c j => wittVectorMemDep_2 c j,
    fun l hl j hj => aevalEqMemDep m l hl j hj⟩
end Arithmetic.HomogSquarefreeCond.AlgA
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.HomogSquarefreeCond
namespace PrimeMvPolyCond_4
section dep18
variable {σ K : Type} [CommRing K]
/-- 逐点定义mvPolyAux_473。 -/
def mvPolyAux_473 (w : σ → ℕ) : WVD.MulSubgroups (MvPolynomial σ K) where
  F γ :=
    { carrier := {b | ∀ d ∈ b.support, (Finsupp.weight w d : ℤ) = γ}
      zero_mem' := by simp, add_mem' := fun {a b} ha hb d hd => by
        classical
        exact (Finset.mem_union.1 (support_add hd)).elim (ha d) (hb d)
      neg_mem' := fun {a} ha d hd => ha d (by rwa [support_neg] at hd) }
  one := by
    intro d hd
    rw [← C_1, C_apply] at hd
    rw [Finset.mem_singleton.1 (support_monomial_subset hd)]; simp
  mul := by
    classical
    intro x y a b ha hb d hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.1 (support_mul a b hd)
    rw [map_add, Nat.cast_add, ha d₁ hd₁, hb d₂ hd₂]
end dep18
/-- 用归纳法证明属于Φ.F。 -/
theorem powMembership_4 {S : Type} [CommRing S] (Φ : WVD.MulSubgroups S) {a : S} {γ : ℤ} (ha : a ∈ Φ.F γ) (n : ℕ) :
    a ^ n ∈ Φ.F (n * γ) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [pow_succ, h]; exact Φ.mul ih ha
/-- 用归纳法证明属于Φ.F。 -/
theorem prodMembership_5 {S τ : Type} [CommRing S] (Φ : WVD.MulSubgroups S) (s : Finset τ) (f : τ → S) (g : τ → ℤ)
    (h : ∀ t ∈ s, f t ∈ Φ.F (g t)) : ∏ t ∈ s, f t ∈ Φ.F (∑ t ∈ s, g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact Φ.mul (h t (Finset.mem_insert_self t s))
        (ih fun u hu => h u (Finset.mem_insert_of_mem hu))
section degrees
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {natural37 : κ → ℕ} {K : Type} [CommRing K]
/-- 改写后证明属于smDep。 -/
theorem depMembership_2 (ω : ι → ℝ) : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
  intro _ ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  show Finsupp.weight _ 0 ≤ (0 : ℝ)
  simp
/-- 由ha推出属于smDep。 -/
theorem depBound {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : psIdl K dep} (h : Q ∈ smDep p dep K ω γ) :
    Q ∈ smDep p dep K ω γ' :=
  fun _ ha => le_trans (h ha) hγ
variable [Fact p.Prime]
/-- 用归纳法证明属于smDep。 -/
theorem prodMemSubmDep_6 {τ : Type} {ω : ι → ℝ} (s : Finset τ) (f : τ → psIdl K dep) (γ : τ → ℝ)
    (h : ∀ t ∈ s, f t ∈ smDep p dep K ω (γ t)) : ∏ t ∈ s, f t ∈ smDep p dep K ω (∑ t ∈ s, γ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_2 ω
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact mulDep (h t (Finset.mem_insert_self t s))
        (ih fun u hu => h u (Finset.mem_insert_of_mem hu))
/-- 改写后证明idlEqP恒等式。 -/
theorem supp6 {m : ℕ} (hDepPos_3 : ∀ l, dep l = m + 1) (a : ProjH dep) :
    idlEqP p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [natBd, hDepPos_3, pow_succ, pow_succ]
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]
/-- 整理多项式得属于smDep。 -/
theorem depMemSubmDep_13 {m : ℕ} (hDepPos_3 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ : ℝ}
    (x : Pt p ι (psIdl K natural37))
    (hx : ∀ v : inrE dep, (x v.1.1).coeff v.1.2 ∈ smDep p natural37 K ω'
        (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    (a : ProjH dep) : ev K dep x (monomial a 1) ∈ smDep p natural37 K ω' (Λ * idlEqP p 1 a) := by
  have h : ev K dep x (monomial a 1) = ∏ v ∈ a.support, (x v.1.1).coeff v.1.2 ^ a v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  rw [h, supp6 hDepPos_3, Finset.mul_sum]
  refine prodMemSubmDep_6 _ _ _ fun v _ => ?_
  convert powDep (hx v) (a v) using 2
  ring
/-- 改写后证明属于smDep。 -/
theorem depMemDep {m : ℕ} (hDepPos_3 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ γ : ℝ} (hΛ : 0 ≤ Λ)
    (x : Pt p ι (psIdl K natural37))
    (hx : ∀ v : inrE dep, (x v.1.1).coeff v.1.2 ∈ smDep p natural37 K ω'
        (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K 1 γ) : ev K dep x Q ∈ smDep p natural37 K ω' (Λ * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _ (depBound (mul_le_mul_of_nonneg_left (hQ ha) hΛ)
      (depMemSubmDep_13 hDepPos_3 x hx a))
end degrees
section existsMvPolyAeval_3
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)
/-- 逐点定义ElimInrCarrier。 -/
abbrev ElimInrCarrier : Type := inrE (fun _ : Fin 5 => m + 1) ⊕ Fin (m + 1)
/-- 逐点定义supportSup_2。 -/
def supportSup_2 : ElimInrCarrier m → ℕ := Sum.elim (fun v => p ^ v.1.2) fun _ => 0
/-- 逐点定义elimAux_53。 -/
def elimAux_53 : ElimInrCarrier m → ℕ := Sum.elim (fun _ => 0) fun j => p ^ (j : ℕ)
/-- 按条件分段定义wittVectorMvPoly。 -/
def wittVectorMvPoly (j₀ : Fin 5) : WittVector p (MvPolynomial (ElimInrCarrier m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inl ⟨(j₀, j), h⟩) else 0
/-- 按条件分段定义wittVectorMvPoly_2。 -/
def wittVectorMvPoly_2 : WittVector p (MvPolynomial (ElimInrCarrier m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inr ⟨j, h⟩) else 0
/-- 由WittVector.map构造mvPolyAux_244。 -/
def mvPolyAux_244 (c' : WittVector p K) (j₀ : Fin 5) : Pt p (Fin 2) (MvPolynomial (ElimInrCarrier m) K) :=
  ![0, WittVector.map C c' * wittVectorMvPoly p K m j₀ * wittVectorMvPoly_2 p K m]
/-- 逐点定义该量。 -/
def formallySmoothIsLocalRing (r : ℕ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K))
    (w : WittVector p (psIdl K (arithAux_2 r m))) :
    MvPolynomial (ElimInrCarrier m) K →ₐ[K] psIdl K (arithAux_2 r m) :=
  aeval (Sum.elim (fun v => (aevalAevalEq p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)
variable {p K m}
/-- 改写后证明属于mvPolyAux_473。 -/
theorem mvPolyMembership_52 {σ : Type} (w : σ → ℕ) (c : K) : C c ∈ (mvPolyAux_473 (K := K) w).F 0 := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
  simp
/-- 改写后证明属于mvPolyAux_473。 -/
theorem mvPolyMembership_39 {σ : Type} (w : σ → ℕ) (s : σ) : X s ∈ (mvPolyAux_473 (K := K) w).F (w s) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single s 1) (1 : K)).support := hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd'), Finsupp.weight_single, smul_eq_mul,
      one_mul]
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem mvPolyAux_255 {w : ElimInrCarrier m → ℕ} (a b : ℤ) (hab : a + b = 1)
    (hrel : ∀ (j₀ : Fin 5) (j : ℕ) (h : j < m + 1), (w (Sum.inl ⟨(j₀, j), h⟩) : ℤ) =
        a * (p : ℤ) ^ j)
    (hValuedStrictBound : ∀ (j : ℕ) (h : j < m + 1), (w (Sum.inr ⟨j, h⟩) : ℤ) = b * (p : ℤ) ^ j)
    (c' : WittVector p K) (j₀ : Fin 5) (l : Fin 2) :
        WVD.AnalyticAtH (mvPolyAux_473 w) 1 m (mvPolyAux_244 p K m c' j₀ l) := by
  have hc : WVD.AnalyticAtH (mvPolyAux_473 (K := K) w) 0 m (WittVector.map C c') := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]; exact mvPolyMembership_52 w _
  have hr : WVD.AnalyticAtH (mvPolyAux_473 (K := K) w) a m (wittVectorMvPoly p K m j₀) := fun j hj => by
    simp only [wittVectorMvPoly, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hrel j₀ j]
    exact mvPolyMembership_39 w _
  have hw : WVD.AnalyticAtH (mvPolyAux_473 (K := K) w) b m (wittVectorMvPoly_2 p K m) := fun j hj => by
    simp only [wittVectorMvPoly_2, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hValuedStrictBound j]
    exact mvPolyMembership_39 w _
  fin_cases l
  · exact WVD.AnalyticAtH.aevalIff
  · exact ((hc.mul hr).mul hw).ofeqA (by rw [zero_add, hab])
end existsMvPolyAeval_3
section formallySmoothIsLocalRing
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)}
  {w : WittVector p (psIdl K (arithAux_2 r m))} {c' : WittVector p K} {j₀ : Fin 5}
/-- 改写后证明属于mvPolyAux_473。 -/
theorem mvPolyMonomial_4 {w' : ElimInrCarrier m → ℕ}
    (hMvPEqK : ∀ l, WVD.AnalyticAtH (mvPolyAux_473 (K := K) w') 1 m (mvPolyAux_244 p K m c' j₀ l))
    (I : ProjH (depA 2 (m + 1))) :
    ev K (depA 2 (m + 1)) (mvPolyAux_244 p K m c' j₀) (monomial I 1) ∈
      (mvPolyAux_473 w').F (∑ v ∈ I.support, (I v : ℤ) * (1 * (p : ℤ) ^ v.1.2)) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact prodMembership_5 _ _ _ _ fun v _ => powMembership_4 _ (hMvPEqK v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (I v)
/-- 整理多项式得幂恒等式。 -/
theorem weightEqPowP79 {w' : ElimInrCarrier m → ℕ} (hMvPEqK : ∀ l,
    WVD.AnalyticAtH (mvPolyAux_473 (K := K) w') 1 m (mvPolyAux_244 p K m c' j₀ l))
    (I : ProjH (depA 2 (m + 1))) {d : ElimInrCarrier m →₀ ℕ}
    (hd : d ∈ (ev K (depA 2 (m + 1)) (mvPolyAux_244 p K m c' j₀) (monomial I 1)).support) :
    (Finsupp.weight w' d : ℝ) / (p : ℝ) ^ m = idlEqP p 1 I := by
  have h := congrArg (Int.cast : ℤ → ℝ) (mvPolyMonomial_4 hMvPEqK I d hd)
  push_cast at h
  rw [h, supp6 (fun _ => rfl), Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring
end formallySmoothIsLocalRing
section algMapIff
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)}
  {w : WittVector p (psIdl K (arithAux_2 r m))} {c' : WittVector p K} {j₀ : Fin 5}
/-- 逐点定义该量。 -/
def finsuppEquivFunOnFinite_3 (d : ElimInrCarrier m →₀ ℕ) : ProjH (fun _ : Fin 5 => m + 1) :=
  Finsupp.equivFunOnFinite.symm fun v => d (Sum.inl v)
/-- 改写后证明idlEqP恒等式。 -/
theorem finsuppEq_29 (d : ElimInrCarrier m →₀ ℕ) :
    idlEqP p 1 (finsuppEquivFunOnFinite_3 d) = (Finsupp.weight (supportSup_2 p m) d : ℝ) / (p : ℝ) ^ m := by
  rw [supp6 (fun _ => rfl), Finset.sum_subset (Finset.subset_univ _)
    (fun v _ hvAux => by rw [Finsupp.notMem_support_iff.1 hvAux, Nat.cast_zero, zero_mul]),
    Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [finsuppEquivFunOnFinite_3, supportSup_2, Finset.sum_div, mul_div_assoc]
end algMapIff
end PrimeMvPolyCond_4
end Arithmetic.HomogSquarefreeCond.AlgA
end
end
end

/- P.M08771 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open Finset
/-- 用归纳法证明属于range。 -/
private theorem rangeLePow_18 (d : ℝ) (hd : 1 ≤ d) (n : ℕ) :
    (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) ≤ (d - 7 / 8) * (8 * d) ^ (n + 1) := by
  induction n with
  | zero => simp; nlinarith
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have hx : 0 ≤ (8 * d) ^ (n + 1) := by positivity
    have hpowA : (8 * d) ^ (n + 1 + 1) = (8 * d) ^ (n + 1) * (8 * d) := pow_succ _ _
    rw [hpowA]
    nlinarith
/-- 由多项式不等式推出属于range。 -/
private theorem evalLeMax (d K κ : ℝ) (hd : 1 ≤ d) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (n : ℕ) :
    d * (K + κ) + (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) * (K + κ + 1) ≤
      (8 * d) ^ (n + 1) * (K + κ + 1) * (d - 3 / 4) := by
  rw [← sum_mul]
  have hg := rangeLePow_18 d hd n
  have hE : 0 ≤ K + κ + 1 := by linarith
  have hx : 8 * d ≤ (8 * d) ^ (n + 1) := le_self_pow₀ (by linarith) (by omega)
  nlinarith [mul_le_mul_of_nonneg_right hg hE, mul_le_mul_of_nonneg_right hx hE]
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addBound_326 (s m κ d q t : ℕ) (hd : 1 ≤ d) (hq : 3 ≤ q) :
    10 * d * (2 * submMaxBeta_2 q m + 9 * d * q) ≤ arithAbelianHeights_8 s m κ d q t := by
  have hr : 1 ≤ maxCandidateOrder q t ^ 4 := Nat.one_le_pow _ _ (by unfold maxCandidateOrder; positivity)
  have hE : 1 ≤ submMaxBeta_5 q s (cardMaxCandidateOrder s q t) m κ := by unfold submMaxBeta_5; omega
  have hx : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have hG : d ≤ submMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ (d + 1) := by
    simp only [submMaxBeta_3]; nlinarith
  unfold arithAbelianHeights_8 cardAux
  set X := submMaxBeta_4 s (cardMaxCandidateOrder s q t) m + submMaxBeta q s (cardMaxCandidateOrder s q t) m
  set K' := submMaxBeta_2 q m
  set G := submMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ (d + 1)
  set R := maxCandidateOrder q t ^ 4
  have h1 : 2 * K' + 9 * d * q ≤ 10 * q * (K' + X + G) := by nlinarith
  calc 10 * d * (2 * K' + 9 * d * q) ≤ 10 * d * (10 * q * (K' + X + G)) := by gcongr
    _ = 100 * d * q * 1 * (K' + X + G) := by ring
    _ ≤ 100 * d * q * R * (K' + X + G) := by gcongr
    _ = _ := by simp only [X]; ring
/-- 清分母后证明和式非负。 -/
private theorem maxCandidateOrderNonneg (q t : ℕ) (hq : 3 ≤ q) (h o A J : ℝ)
    (w : IhCases (maxCandidateOrder q t) → ℝ)
    (hJA : 0 < J) (hh : 0 < h) (ho : 0 ≤ o) :
    0 ≤ maxBeta q (maxCandidateOrder q t) (betaAux q (maxCandidateOrder q t) h o A J w) ∧
      maxBeta q (maxCandidateOrder q t) (betaAux q (maxCandidateOrder q t) h o A J w) ≤ (h + o) / J := by
  have hr : (0 : ℝ) < maxCandidateOrder q t := by unfold maxCandidateOrder; push_cast; positivity
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  simp only [maxBeta, betaAux]
  simp
  refine ⟨?_, ?_⟩
  · exact Or.inl (by positivity)
  have hβ : (maxCandidateOrder q t : ℝ) * ((q * h - A + o) / (maxCandidateOrder q t * J)) = (q * h - A + o) / J := by
    field_simp
  rw [hβ, ← add_div, div_div, div_le_div_iff₀ (by positivity) hJA]
  nlinarith [mul_nonneg (mul_nonneg ho hJA.le) (by linarith : (0 : ℝ) ≤ q - 2)]
/-- 由多项式不等式推出该结论。 -/
theorem hdUnfold : MaxCandidateOrderInlCond_2 := by
  intro d q t s m κ h o A w hd hq hh ho hsMem _ _ j hj1 hjd
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hJA : 0 < arithAux_25 d q m h := by unfold arithAux_25; positivity
  obtain ⟨hOneDivPosEq_2, hAevalEqPow⟩ := maxCandidateOrderNonneg q t hq h o A (arithAux_25 d q m h) w hJA hh ho
  have hk : 10 * (d : ℝ) * (2 * (submMaxBeta_2 q m : ℝ) + 9 * d * q) ≤ (arithAbelianHeights_8 s m κ d q t : ℝ) := by
    exact_mod_cast addBound_326 s m κ d q t hd hq
  simp only [inlAux_4, submMaxBeta_3, submMaxBeta_5]
  push_cast
  set J := arithAux_25 d q m h with hJdef
  set χ := maxBeta q (maxCandidateOrder q t) (betaAux q (maxCandidateOrder q t) h o A J w)
  set K := (submMaxBeta q s (cardMaxCandidateOrder s q t) m : ℝ)
  set k := (arithAbelianHeights_8 s m κ d q t : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set G := (8 * (d : ℝ)) ^ (i + 1) * (K + κ + 1)
  have hC := evalLeMax d K κ hd' hK hκ i
  have hC0Aux : 0 ≤ d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1),
      (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) := by
    have : 0 ≤ ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) :=
      sum_nonneg fun x _ => by positivity
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  refine ⟨mul_nonneg hC0Aux hOneDivPosEq_2, ?_⟩
  have hG : 8 ≤ G := by
    have h8Aux : 8 * (d : ℝ) ≤ (8 * d) ^ (i + 1) := le_self_pow₀ (by linarith) (by omega)
    have : 1 ≤ K + κ + 1 := by linarith
    nlinarith
  have hJLeLog : J ≤ h * k := by
    rw [hJdef, arithAux_25]
    nlinarith [mul_le_mul_of_nonneg_right hk hh.le]
  have hk0Aux : 0 < k := by
    have : 0 < 10 * (d : ℝ) * (2 * (submMaxBeta_2 q m : ℝ) + 9 * d * q) := by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq
      positivity
    linarith
  have hKLeJ : 1 / k ≤ h / J := by
    rw [div_le_div_iff₀ hk0Aux hJA]
    linarith
  have hsize : (d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1),
      (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1)) * χ ≤
      G * (d - 3 / 4) * ((h + o) / J) :=
    mul_le_mul hC hAevalEqPow hOneDivPosEq_2 (by nlinarith)
  have key : G * (d - 3 / 4) * (h + o) + h ≤ G * (d * (h - o)) := by
    nlinarith [mul_le_mul_of_nonneg_left hsMem (by linarith : (0 : ℝ) ≤ G),
        mul_nonneg (by linarith : (0 : ℝ) ≤ G) ho,
      mul_nonneg (by linarith : (0 : ℝ) ≤ G - 2) hh.le]
  calc _ ≤ G * (d - 3 / 4) * ((h + o) / J) + h / J := add_le_add hsize hKLeJ
    _ = (G * (d - 3 / 4) * (h + o) + h) / J := by ring
    _ ≤ G * (d * (h - o)) / J := div_le_div_of_nonneg_right key hJA.le
    _ = G * (d * (h - o) / J) := by ring
end Arithmetic.HomogSquarefreeCond
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open APF MvPolynomial
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex)
namespace PrimeCharPCond_16
variable {R : Type} [CommRing R]
/-- 由多项式不等式推出和式的上界。 -/
theorem logBound_66 {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have hs : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, hs]
  have hshift := Finset.sum_range_succ' (fun i => i) (r ^ 2)
  rw [add_zero] at hshift
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2), ← hshift]
  have hg := Finset.sum_range_id_mul_two (r ^ 2 + 1)
  simp only [Nat.add_sub_cancel] at hg
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by
    have : 4 ≤ r ^ 2 := by nlinarith
    nlinarith
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith
end PrimeCharPCond_16
end Arithmetic.HomogSquarefreeCond
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open MvPolynomial NumberField Arithmetic.modularCard
namespace NumberFieldMvPolyCond_56
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明乘积的上界。 -/
theorem mulLeAdd_3 (x y : 𝓞 F) : localHeight (x * y) ≤ localHeight x + localHeight y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    push_cast
    exact house_mul_le _ _
  unfold localHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _)
        (by positivity))
/-- 改写后证明localHeight恒等式。 -/
theorem houseCanonicalEmbeddingEq (x : 𝓞 F) : localHeight (-x) = localHeight x := by
  unfold localHeight house
  push_cast
  rw [map_neg, norm_neg]
/-- 改写后证明localHeight恒等式。 -/
theorem arithEqLog (n : ℤ) : localHeight (n : 𝓞 F) = intHt n := by
  have h : ((n : 𝓞 F) : F) = (n : F) := map_intCast (algebraMap (𝓞 F) F) n
  unfold localHeight intHt
  rw [h, house_intCast, Int.cast_abs]
/-- 改写后证明localHeight为零。 -/
theorem endAux_5 : localHeight (1 : 𝓞 F) = 0 := by
  have h := arithEqLog (F := F) 1
  push_cast at h
  rw [h]
  simp [intHt]
/-- 改写后证明localHeight为零。 -/
theorem valueEqZero_33 : localHeight (0 : 𝓞 F) = 0 := by
  have h := arithEqLog (F := F) 0
  push_cast at h
  rw [h]
  simp [intHt]
/-- 用归纳法证明幂的上界。 -/
theorem powLeMul (x : 𝓞 F) (n : ℕ) : localHeight (x ^ n) ≤ n * localHeight x := by
  induction n with
  | zero => simp [endAux_5]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [mulLeAdd_3 (x ^ n) x]
end NumberFieldMvPolyCond_56
end Arithmetic.HomogSquarefreeCond
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open APF Polynomial
namespace PrimeMvPolyCond_16
section SubgroupCoreCondCond
variable {R : Type} [CommRing R] {q : ℕ}
/-- 化简后证明和式恒等式。 -/
theorem addEqQ_3 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (h : G.coeff d ≠ 0) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG h
/-- 用外延性验证两项恒等式。 -/
theorem dEqE_3 {d e : Fin 2 →₀ ℕ} (hde : d 0 + d 1 = e 0 + e 1) (h1 : d 1 = e 1) :
    d = e := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; omega
  · simpa using h1
/-- 化简后证明polynomialAux_7恒等式。 -/
theorem supportEq_12 (G : MvPolynomial (Fin 2) R) :
    polynomialAux_7 G = ∑ d ∈ G.support, Polynomial.C (G.coeff d) * X ^ d 1 := by
  simp [polynomialAux_7, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two,
    Polynomial.algebraMap_eq]
/-- 分情形证明系数恒等式。 -/
theorem coeffEq_181 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (d : Fin 2 →₀ ℕ) (hd : d 0 + d 1 = q) : (polynomialAux_7 G).coeff (d 1) = G.coeff d := by
  rw [supportEq_12, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single d]
  · simp
  · intro b hb hbdAux
    by_cases h1 : d 1 = b 1
    · exact absurd (dEqE_3 (by rw [addEqQ_3 hG
        (MvPolynomial.mem_support_iff.1 hb), hd]) h1.symm) hbdAux
    · simp [h1]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']
/-- 由整数约束推出系数为零。 -/
theorem coeffEqZero_32 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) {j : ℕ}
    (hj : q < j) : (polynomialAux_7 G).coeff j = 0 := by
  rw [supportEq_12, finsetSum_coeff]
  refine Finset.sum_eq_zero fun b hb => ?_
  have := addEqQ_3 hG (MvPolynomial.mem_support_iff.1 hb)
  have hNeA : j ≠ b 1 := by omega
  simp [coeff_C_mul, coeff_X_pow, hNeA]
/-- 由整数约束推出系数恒等式。 -/
theorem coeffEqRangeCoeff {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) :
    (polynomialAux_7 G).coeff q = rangeCoeff G 0 1 := by
  have h := coeffEq_181 hG (Finsupp.single 1 q) (by simp)
  simp only [Finsupp.single_eq_same] at h
  rw [h, rangeCoeff, MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro b hb hbdAux
    have hsum := addEqQ_3 hG (MvPolynomial.mem_support_iff.1 hb)
    have h0 : b 0 ≠ 0 := fun h0 => hbdAux (dEqE_3 (by simp; omega) (by simp; omega))
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']
/-- 用反证法证明两项恒等式。 -/
theorem gEqH_4 {G H : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (hH : H.IsHomogeneous q) (h : polynomialAux_7 G = polynomialAux_7 H) : G = H := by
  ext d
  by_cases hd : d 0 + d 1 = q
  · rw [← coeffEq_181 hG d hd, ← coeffEq_181 hH d hd, h]
  · have hG0Aux : G.coeff d = 0 := by
      by_contra h'; exact hd (addEqQ_3 hG h')
    have hH0 : H.coeff d = 0 := by
      by_contra h'; exact hd (addEqQ_3 hH h')
    rw [hG0Aux, hH0]
/-- 由rwa推出polynomialAux_7恒等式。 -/
theorem natDegreeEqQ_2 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (h : rangeCoeff G 0 1 ≠ 0) : (polynomialAux_7 G).natDegree = q := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rwa [coeffEqRangeCoeff hG])
  exact natDegree_le_iff_coeff_eq_zero.2 fun N hN => coeffEqZero_32 hG hN
/-- 化简后证明MvPolynomial.C。 -/
theorem mvPolyHomog_23 (c : R) (θ : Fin q → R) :
    (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R).IsHomogeneous q := by
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun v => (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0 : MvPolynomial (Fin 2) R))
    (fun _ => 1) fun v _ => (MvPolynomial.isHomogeneous_X R 1).sub
      (MvPolynomial.isHomogeneous_C_mul_X (θ v) 0)
  simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c).mul hp
/-- 化简后证明乘积恒等式。 -/
theorem mvPolyEqPoly_11 (c : R) (θ : Fin q → R) :
    polynomialAux_7 (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C
        (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R) = Polynomial.C c * ∏ v, (X - Polynomial.C (θ v)) := by
  simp [polynomialAux_7, map_prod, Polynomial.algebraMap_eq]
end SubgroupCoreCondCond
section Witt
variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
/-- 分情形证明属于Ideal.span。 -/
theorem idealIffCoeff_2 (z : WittVector p k) :
    z ∈ Ideal.span {(p : WittVector p k)} ↔ z.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [mul_comm, ← WittVector.verschiebung_frobenius, WittVector.verschiebung_coeff_zero]
  · intro h
    by_cases hz : z = 0
    · rw [hz]; exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
    cases m with
    | zero => simp at h; exact absurd h hb
    | succ m => exact (dvd_pow_self _ (Nat.succ_ne_zero m)).mul_right _
/-- 改写后证明所需的ρ存在。 -/
theorem evalEqCoeff_3 (f : (WittVector p k)[X]) (hf : IsUnit f.leadingCoeff) (a : k)
    (ha : (f.map WittVector.constantCoeff).eval a = 0)
    (hd : (f.map WittVector.constantCoeff).derivative.eval a ≠ 0) :
    ∃ ρ : WittVector p k, f.eval ρ = 0 ∧ ρ.coeff 0 = a := by
  have := WittVector.isAdicCompleteIdealSpanP (p := p) (k := k)
  have := IsAdicComplete.henselianRing (WittVector p k) (Ideal.span {(p : WittVector p k)})
  have hφ : ∀ x : WittVector p k, WittVector.constantCoeff x = x.coeff 0 := fun _ => rfl
  have c0 : ∀ (g : (WittVector p k)[X]) (x : WittVector p k),
      (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
    intro g x
    rw [← hφ, ← hφ, eval_map, eval₂_hom]
  obtain ⟨u, hu⟩ := hf
  have hmonAux : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  have hgm : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).map WittVector.constantCoeff =
      Polynomial.C (WittVector.constantCoeff (↑u⁻¹ : WittVector p k)) * f.map
          WittVector.constantCoeff := by
    rw [Polynomial.map_mul, Polynomial.map_C]
  have hcu : WittVector.constantCoeff (↑u⁻¹ : WittVector p k) ≠ 0 :=
    (u⁻¹.isUnit.map WittVector.constantCoeff).ne_zero
  obtain ⟨ρ, hρ, hTsupportEqBallSubsetBall⟩ := HenselianRing.is_henselian _ hmonAux (WittVector.teichmuller p a) (by
      rw [idealIffCoeff_2, c0, WittVector.teichmuller_coeff_zero, hgm, eval_mul, eval_C, ha,
          mul_zero])
    (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := k) _ ?_)
      rw [c0, WittVector.teichmuller_coeff_zero, ← derivative_map, hgm, derivative_C_mul, eval_mul,
        eval_C]
      exact mul_ne_zero hcu hd)
  refine ⟨ρ, ?_, ?_⟩
  · have e : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).eval ρ = 0 := hρ
    rw [eval_mul, eval_C] at e
    exact (u⁻¹.isUnit.mul_right_eq_zero).1 e
  · have e := (idealIffCoeff_2 p _).1 hTsupportEqBallSubsetBall
    have hs : (ρ - WittVector.teichmuller p a).coeff 0 = ρ.coeff 0 - a := by
      rw [← hφ, map_sub, hφ, hφ, WittVector.teichmuller_coeff_zero]
    rw [hs, sub_eq_zero] at e
    exact e
end Witt
end PrimeMvPolyCond_16
open PrimeMvPolyCond_16
/-- 逐点验证PrimeMvPolyCond_16。 -/
theorem hfdefWittVector : PrimeMvPolyCond_16 := by
  intro p _ q G _ hG hg wittVectorSubfield_16 u w hΔ hrel
  classical
  set f := polynomialAux_7 G with hfdefCore
  set φ : WittVector p (ResGeo.PFC p) →+* ResGeo.PFC p := WittVector.constantCoeff
  have hg0 : rangeCoeff G 0 1 ≠ 0 := hg.ne_zero
  have hdegAux : f.natDegree = q := natDegreeEqQ_2 hG hg0
  have hlead : f.leadingCoeff = rangeCoeff G 0 1 := by
    rw [leadingCoeff, hdegAux, hfdefCore, coeffEqRangeCoeff hG]
  have rEqZero : f ≠ 0 := fun h => hg0 (by rw [← hlead, h, leadingCoeff_zero])
  set fb := f.map φ with hfb
  have hφg : φ (rangeCoeff G 0 1) ≠ 0 := (hg.map φ).ne_zero
  have hMapRingHomEqNatDegree_2 : fb.natDegree = q := by
    rw [hfb, natDegree_map_of_leadingCoeff_ne_zero _ (by rwa [hlead]), hdegAux]
  have hc : φ wittVectorSubfield_16 ≠ 0 := (hΔ.map φ).ne_zero
  have hEq34 : u.map φ * fb + w.map φ * fb.derivative = Polynomial.C (φ wittVectorSubfield_16) := by
    rw [hfb, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hrel,
      Polynomial.map_C]
  have hsep : fb.Separable := by
    refine ⟨Polynomial.C (φ wittVectorSubfield_16)⁻¹ * u.map φ, Polynomial.C (φ wittVectorSubfield_16)⁻¹ * w.map φ, ?_⟩
    calc Polynomial.C (φ wittVectorSubfield_16)⁻¹ * u.map φ * fb + Polynomial.C (φ wittVectorSubfield_16)⁻¹ * w.map φ * fb.derivative
        = Polynomial.C (φ wittVectorSubfield_16)⁻¹ * (u.map φ * fb + w.map φ * fb.derivative) := by ring
      _ = 1 := by rw [hEq34, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
  have hcard : fb.roots.card = q := by
    have := IsAlgClosed.card_aroots_eq_natDegree (A := ResGeo.PFC p) (B := ResGeo.PFC p)
        (p := fb)
    simpa [aroots, hMapRingHomEqNatDegree_2] using this
  set s := fb.roots.toFinset
  have hs : Fintype.card s = q := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots hsep), hcard]
  set e := Fintype.equivFinOfCardEq hs
  set a : Fin q → ResGeo.PFC p := fun v => (e.symm v : ResGeo.PFC p)
  have ha : Function.Injective a := fun v v' h => e.symm.injective (Subtype.ext h)
  have hFbDistinct : fb ≠ 0 := fun h => by simp [h] at hMapRingHomEqNatDegree_2; omega
  have oneLeExpExp : ∀ v, fb.eval (a v) = 0 := fun v =>
    ((mem_roots hFbDistinct).1 (Multiset.mem_toFinset.1 (e.symm v).2))
  have hderAux : ∀ v, fb.derivative.eval (a v) ≠ 0 := by
    intro v h
    have := congrArg (eval (a v)) hEq34
    simp only [eval_add, eval_mul, oneLeExpExp v, h, mul_zero, add_zero, eval_C] at this
    exact hc this.symm
  have hL : ∀ v, ∃ ρ : WittVector p (ResGeo.PFC p), f.eval ρ = 0 ∧ ρ.coeff 0 = a v := fun v =>
    evalEqCoeff_3 p f (by rw [hlead]; exact hg) (a v) (oneLeExpExp v) (hderAux v)
  choose θ hToNNRealEqNNReal resAux_20 using hL
  have hValuePos_26 : (fun v => (θ v).coeff 0) = a := funext resAux_20
  have hInjectiveEq_29 : Function.Injective θ := fun v v' h => ha (by rw [← resAux_20, ← resAux_20, h])
  refine ⟨θ, by rw [hValuePos_26]; exact ha, ?_⟩
  have hnd : (Finset.univ.val.map θ).Nodup := Multiset.Nodup.map hInjectiveEq_29 Finset.univ.nodup
  have hle : Finset.univ.val.map θ ≤ f.roots := (Multiset.le_iff_subset hnd).2 fun x hx => by
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.1 hx
    exact (mem_roots rEqZero).2 (hToNNRealEqNNReal v)
  have hUnivEq_19 : (Finset.univ.val.map θ).card = q := by simp
  have hroots : Finset.univ.val.map θ = f.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [hUnivEq_19, ← hdegAux]; exact card_roots' f)
  have hfac : f = Polynomial.C (rangeCoeff G 0 1) * ∏ v, (X - Polynomial.C (θ v)) := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f) (by rw [← hroots, hUnivEq_19, hdegAux])
    rw [← hroots, Multiset.map_map, hlead] at this
    rw [Finset.prod_eq_multiset_prod]
    exact this.symm
  refine gEqH_4 hG (mvPolyHomog_23 _ θ) ?_
  rw [mvPolyEqPoly_11, ← hfdefCore]
  exact hfac
end Arithmetic.HomogSquarefreeCond
end
end
end

/- P.M14092 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.HomogSquarefreeCond
open APF.PPM.WCP.SuppWt (isHomEqPow)
namespace MvPolyHomogCond_16
variable {K : Type} [Field K] {d r : ℕ}
/-- 分情形证明φ.totalDegree的上界。 -/
theorem totalDegreeLeN {σ : Type} {φ : MvPolynomial σ K} {n : ℕ}
    (hφ : φ.IsHomogeneous n) : φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (hφ.totalDegree h0).le
/-- 由trans推出和式的上界。 -/
theorem totalDegreeLeB {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (hf : ∀ j ∈ s, (f j).totalDegree ≤ n) : (∑ j ∈ s, f j).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le hf)
/-- 改写后证明MvPolynomial为零。 -/
theorem mvPolyEqZero_9 {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _
/-- 由valuationEqSubring构造totalDegreeMul。 -/
def totalDegreeMul (r : ℕ) (i : Fin d) : Fin 2 → IhCases r × Fin d :=
  ![(IhCases.valuationEqSubring, i), (IhCases.polynomialMvPoly_4, i)]
/-- 由rename构造mvP342。 -/
def mvP342 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  rename (Equiv.swap (0 : Fin 2) 1) h
/-- 改写后证明mvP342非零。 -/
theorem mvPolyNeZero_34 {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : mvP342 h ≠ 0 := by
  intro e
  apply h0
  exact rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective (by rw [map_zero]; exact e)
/-- 验证mvP342。 -/
theorem mvPolyHomog_34 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (mvP342 h).IsHomogeneous δ :=
  hh.rename_isHomogeneous
/-- 化简后证明rename恒等式。 -/
theorem renameEq_16 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (totalDegreeMul r i) (mvP342 (h i)) = mvPolyAux_63 K d r h i := by
  have e : (rename (totalDegreeMul r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp
      (rename (Equiv.swap (0 : Fin 2) 1)) = aeval ![X (IhCases.polynomialMvPoly_4, i), X (IhCases.valuationEqSubring, i)] :=
    algHom_ext fun j => by fin_cases j <;> simp [totalDegreeMul]
  exact DFunLike.congr_fun e (h i)
/-- 由IhCases.inlInr_9构造mvPolyAux_60。 -/
def mvPolyAux_60 (r : ℕ) (i : Fin d) : MvPolynomial (IhCases r × Fin d) K :=
  X (IhCases.inlInr_9, i) * X (IhCases.polynomialMvPoly_4, i) + X (IhCases.inlInr_12, i) * X (IhCases.valuationEqSubring, i)
/-- 用幂运算定义mvPolyAux_510。 -/
def mvPolyAux_510 (r : ℕ) (i : Fin d) (G k : ℕ) : MvPolynomial (IhCases r × Fin d) K :=
  X (IhCases.inlInr_9, i) ^ k * X (IhCases.inlInr_12, i) ^ (G - k) *
      (G.choose k : MvPolynomial (IhCases r × Fin d) K)
/-- 以求和定义mvPolyAux_542。 -/
def mvPolyAux_542 (r : ℕ) (i : Fin d) (c : K) (G : ℕ) : MvPolynomial (IhCases r × Fin d) K :=
  ∑ j ∈ Finset.range G, mvPolyAux_60 r i ^ j * C c ^ (G - 1 - j)
/-- 化简后证明mvPolyAux_60的上界。 -/
theorem mvPolyAux_486 (i : Fin d) :
    (mvPolyAux_60 (K := K) r i).totalDegree ≤ 2 := by
  unfold mvPolyAux_60
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
    refine (totalDegree_mul _ _).trans ?_ <;> simp
/-- 由整数约束推出mvPolyAux_510的上界。 -/
theorem mvPolyAux_582 (i : Fin d) {G k : ℕ} (hk : k ≤ G) :
    (mvPolyAux_510 (K := K) r i G k).totalDegree ≤ G := by
  unfold mvPolyAux_510
  have h1 := totalDegree_mul (X (IhCases.inlInr_9, i) ^ k * X (IhCases.inlInr_12, i) ^ (G - k) :
    MvPolynomial (IhCases r × Fin d) K) (G.choose k : MvPolynomial (IhCases r × Fin d) K)
  have h2 := totalDegree_mul (X (IhCases.inlInr_9, i) ^ k : MvPolynomial (IhCases r × Fin d) K)
    (X (IhCases.inlInr_12, i) ^ (G - k))
  rw [mvPolyEqZero_9] at h1
  simp only [totalDegree_X_pow] at h2
  omega
/-- 由整数约束推出mvPolyAux_542的上界。 -/
theorem mvPolyLeMul_3 (i : Fin d) (c : K) (G : ℕ) :
    (mvPolyAux_542 r i c G).totalDegree ≤ 2 * G := by
  refine totalDegreeLeB _ _ _ fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have h1 := totalDegree_mul (mvPolyAux_60 (K := K) r i ^ j) (C c ^ (G - 1 - j))
  have h2 := totalDegree_pow (mvPolyAux_60 (K := K) r i) j
  have h3 := Nat.mul_le_mul_left j (mvPolyAux_486 (K := K) (r := r) i)
  have h4 : (C c ^ (G - 1 - j) : MvPolynomial (IhCases r × Fin d) K).totalDegree = 0 := by
    rw [← map_pow, totalDegree_C]
  omega
/-- 分情形证明所需的Q₁存在。 -/
theorem totalDegreeEqMvPoly (h : Fin d → MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d)
    (h0 : h i ≠ 0)
    (hh : (h i).IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (IhCases r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      mvPolyAux_63 K d r h i * Q₁ + X (IhCases.polynomialMvPoly_4, i) ^ G * Q₂ =
        X (IhCases.polynomialMvPoly_4, i) ^ δ * mvPolyAux_60 r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 1 ^ k * X 0 ^ (G - k)) = mvP342 (h i) * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 1 ^ k * X 0 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (1 : Fin 2) k).mul
            (isHomogeneous_X_pow (R := K) (0 : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := isHomEqPow (mvPolyNeZero_34 h0) (mvPolyHomog_34 hh) hF
          (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), mvPolyAux_510 r i G k * rename (totalDegreeMul r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), mvPolyAux_510 r i G k * rename (totalDegreeMul r i) (q₂ k), ?_, ?_, ?_⟩
  · refine totalDegreeLeB _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvPolyAux_582 i hk')
      ((totalDegree_rename_le _ _).trans (totalDegreeLeN (h₁ k)))).trans
          (by omega))
  · refine totalDegreeLeB _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvPolyAux_582 i hk')
      ((totalDegree_rename_le _ _).trans (totalDegreeLeN (h₂ k)))).trans
          (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mvPolyAux_60, add_pow,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have algMap6 := congrArg (rename (totalDegreeMul r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have pairEq : totalDegreeMul r i 0 = (IhCases.valuationEqSubring, i) := rfl
    have f1 : totalDegreeMul r i 1 = (IhCases.polynomialMvPoly_4, i) := rfl
    simp only [map_mul, map_add, map_pow, rename_X, renameEq_16, pairEq, f1] at algMap6
    unfold mvPolyAux_510
    simp only [mul_pow]
    linear_combination (-(X (IhCases.inlInr_9, i) ^ k * X (IhCases.inlInr_12, i) ^ (G - k) *
      (G.choose k : MvPolynomial (IhCases r × Fin d) K))) * algMap6
end MvPolyHomogCond_16
open MvPolyHomogCond_16 in
/-- 由整数约束推出MvPolyHomogCond_16。 -/
theorem mvPolyTotalDegreeNeg : MvPolyHomogCond_16 := by
  intro K _ d r h δ G c i h0 hh _
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := totalDegreeEqMvPoly (r := r) h (δ i) G i h0 hh
  refine ⟨Q₁, Q₂, -(X (IhCases.polynomialMvPoly_4, i) ^ δ i * mvPolyAux_542 r i c G), hQ₁, hQ₂, ?_, ?_⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (IhCases.polynomialMvPoly_4, i) ^ δ i : MvPolynomial (IhCases r × Fin d) K)
      (mvPolyAux_542 r i c G)
    have := mvPolyLeMul_3 (r := r) i c G
    simp only [totalDegree_X_pow] at *
    omega
  · have hg : mvPolyAux_542 r i c G * (mvPolyAux_60 r i - C c) = mvPolyAux_60 r i ^ G - C c ^ G :=
      geom_sum₂_mul _ _ _
    have hb : mvPolyAux_157 K d r c i = mvPolyAux_60 r i - C c := rfl
    rw [hb]
    linear_combination (-1 : MvPolynomial (IhCases r × Fin d) K) * hsum + X
        (IhCases.polynomialMvPoly_4, i) ^ δ i * hg
end Arithmetic.HomogSquarefreeCond.AlgA
end
end
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.HomogSquarefreeCond
namespace PrimeWittVectorCond_2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}
variable (p m) in
/-- 按条件分段定义depAux_41。 -/
private def depAux_41 (v : inrE (depA 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2
omit [Fact p.Prime] in
/-- 分情形证明WVD.AnalyticAtH。 -/
private theorem univGt (σ : ℤ) (t : Fin 3) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) (if t = 1 then 0 else σ) m
        (aevalId p (depA 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < depA 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : inrE (depA 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (aevalId p (depA 3 (m + 1)) K t).coeff j = X w := by
    rw [aevalId, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * depAux_41 p m w := by
    by_cases ht : t = 1 <;> simp [depAux_41, w, ht]
  rw [hc, hw]
  exact WVD.mvPMem2 (R := K) (fun v => σ * depAux_41 p m v) w
/-- 改写后证明WVD.AnalyticAtH。 -/
private theorem wittVectorGt_3 (σ : ℤ) (θ : WittVector p K) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) 0 m
        (WittVector.map (C : K →+* psIdl K (depA 3 (m + 1))) θ) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WVD.mvPMem _ _
/-- 整理多项式得WVD.AnalyticAtH。 -/
private theorem mulGt_18 (σ : ℤ) (θ : WittVector p K) (e : ℕ) (i : Fin 2) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) σ m (finrankEqDep p K m θ e i) := by
  have h0 := univGt (p := p) (K := K) (m := m) σ 0
  have h1 := univGt (p := p) (K := K) (m := m) σ 1
  have h2 := univGt (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hθ := ((wittVectorGt_3 σ θ).mul h0).ofeqA (zero_add σ)
  have hl := ((h1.pow e).mul h2).ofeqA (δ := σ) (by ring)
  fin_cases i
  · exact h0
  · exact hθ.add hl
/-- 由线性关系推出Finsupp.weight恒等式。 -/
private theorem finsuppEqSum_8 {θ : WittVector p K} {e : ℕ} {a : ProjH (depA 2 (m + 1))} {c : K}
    {b : ProjH (depA 3 (m + 1))} (hb : b ∈ (ev K _ (finrankEqDep p K m θ e) (monomial a c)).support) :
    Finsupp.weight (depAux_41 p m) b = ∑ i, (domDeg p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (depAux_41 p m) b ≤ σ * ∑ i, (domDeg p a i : ℤ) := by
    intro σ
    have htRank : ev K _ (finrankEqDep p K m θ e) (monomial a c) ∈
        (WVD.mvP14 K fun v => σ * depAux_41 p m v).F (σ * ∑ i, (domDeg p a i : ℤ)) := by
      refine depMem7 (K := K) (dep := depA 2 (m + 1)) (WVD.mvP14 K fun v => σ * depAux_41 p m v)
          (WVD.monotoneMvP _)
        (fun c => ?_) (z := finrankEqDep p K m θ e) (g := fun _ => σ)
            (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact WVD.mvPMem _ c
      · exact mulGt_18 σ θ e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := WVD.mvPIffSupp.1 htRank b hb
    have hσ : Finsupp.weight (fun v => σ * depAux_41 p m v) b = σ * Finsupp.weight (depAux_41 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith
omit [Fact p.Prime] in
/-- 用归纳法证明和式恒等式。 -/
private theorem finsuppEqSum_15 (a : ProjH (depA 2 (m + 1))) :
    Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a = ∑ i, domDeg p a i := by
  induction a using Finsupp.induction_linear with
  | zero => simp [domDeg]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [domDeg]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [domDeg, depAux_2, Finsupp.weight_single]
    · intro i _ hi
      simp [domDeg, Finsupp.weight_single, Ne.symm hi]
    · simp
/-- 改写后证明所需的a存在。 -/
private theorem finsuppEq_73 {θ : WittVector p K} {e : ℕ} {I : ProjH (depA 2 (m + 1))}
    {P : psIdl K (depA 2 (m + 1))} {b : ProjH (depA 3 (m + 1))}
    (hb : b ∈ (ev K _ (finrankEqDep p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support, (Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a : ℤ) =
      Finsupp.weight (depAux_41 p m) b + Finsupp.weight (depAux_2 p (depA 2 (m + 1))) I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, htwAux⟩ := add12 ha'
  refine ⟨a, ha, ?_⟩
  rw [finsuppEqSum_8 hb', finsuppEqSum_15, finsuppEqSum_15, htwAux]
  simp [Finset.sum_add_distrib]
/-- 由整数约束推出属于submAux_85。 -/
private theorem pMembership_7 {θ : WittVector p K} {e : ℕ} {g : ℝ}
    {P P' : psIdl K (depA 2 (m + 1))} {N : ℕ}
    (h : P + P' ∈ submAux_85 p K m θ e g)
    (hP : ∀ a ∈ P.support, Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a = N)
    (hP' : ∀ a ∈ P'.support, Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a ≠ N) :
    P ∈ submAux_85 p K m θ e g := by
  simp only [submAux_85, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
      Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (finrankEqDep p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * idlEqP p 1 I ≤ (b (succPos m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (finrankEqDep p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * idlEqP p 1 I ≤ (b (succPos m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (finrankEqDep p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := finsuppEq_73 hb
    obtain ⟨a', ha', hd'⟩ := finsuppEq_73 hb'
    refine hP' a' ha' ?_
    have := hP a ha
    omega
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb
end PrimeWittVectorCond_2
open PrimeWittVectorCond_2 in
/-- 改写后证明该结论。 -/
theorem supportNonemptyWeightedHomogeneous : PrimeWittVectorCond_2 := by
  intro p _ K _ m q θ R l T s P N h
  classical
  set P₁ := weightedHomogeneousComponent (depAux_2 p (depA 2 (m + 1))) N P
  have hc : ∀ a, P₁.coeff a =
      if Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a = N then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a = N ∧
      a ∈ P.support :=
    fun a ha => by
      rw [mem_support_iff, hc] at ha
      simpa using ha
  have hrestA : ∀ a ∈ (P - P₁).support, Finsupp.weight (depAux_2 p (depA 2 (m + 1))) a ≠ N :=
      fun a ha hw => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hw, sub_self] at ha
    exact ha rfl
  simp only [submAux_78, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨depIffSupp.2 fun a ha => depIffSupp.1 h.1 a (hsupp a ha).2, fun v e he torsionPoints_2 => ?_⟩
  refine pMembership_7 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) hrestA
  rw [add_sub_cancel]
  exact h.2 v e he torsionPoints_2
end Arithmetic.HomogSquarefreeCond.AlgA
end
end
end

/- P.M57476 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
section
noncomputable section
namespace Arithmetic.HomogSquarefreeCond
open Arithmetic.modularCard
/-- 清分母后证明乘积的上界。 -/
private theorem addBound_416 {T q s u r l K' h o A N : ℝ} (hT : 8 ≤ T) (hq : 3 ≤ q) (hs : 0 ≤ s)
    (hu : 1 ≤ u)
    (hr : r = 6 * q * u) (hl : l = 6 * u * (q + 1) * (s + 1)) (hK : 4 * q ≤ K') (hh : 0 < h)
    (ho : 0 ≤ o)
    (hOLeH : 3 * (K' * (T * (l - (2 * s + 1)))) * o ≤ h) (hA : A ≤ q * h + o)
    (hN : N ≤ (q - 2 - 1 / u) * h) :
    (K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o)
        - T * ((r - 1) * l - (s + 1) * r) / r * (q * h - A + o) + h ≤
      T * (l - (2 * s + 1)) * (K' * (h - o) + (1 - 2 / r) * A - N - o) := by
  have hu0 : 0 < u := by linarith
  replace hK : 12 ≤ K' := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr2Aux : 2 ≤ r := by rw [hr]; nlinarith
  have h4 : 4 ≤ u * (q + 1) := by nlinarith
  have hPowEqPowLePowRight_48 : 24 * (s + 1) ≤ l := by
    rw [hl]; nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0:ℝ) ≤ s + 1)]
  have hT0Aux : 0 ≤ T := by linarith
  set G := T * (l - (2 * s + 1)) with hG
  have hG0Aux : 0 ≤ G := mul_nonneg hT0Aux (by linarith)
  set c := T * s + T * (l - 4 * s - 2) / r with hc
  have hc0 : 0 ≤ c := add_nonneg (mul_nonneg hT0Aux hs)
      (div_nonneg (mul_nonneg hT0Aux (by linarith)) hr0.le)
  have hA' : c * A ≤ c * (q * h + o) := mul_le_mul_of_nonneg_left hA hc0
  have hN' : G * N ≤ G * ((q - 2 - 1 / u) * h) := mul_le_mul_of_nonneg_left hN hG0Aux
  have h3 : G * (1 - 2 / r) * (q * h + o) - G * ((q - 2 - 1 / u) * h) - G * o =
      G * (2 + 2 / (3 * u)) * h - 2 * G * o / r := by
    rw [hr]; field_simp; ring
  have h5 : G * (2 / (3 * u)) = T * (4 * (q + 1) * (s + 1)) - T * (2 * (2 * s + 1)) / (3 * u) := by
    rw [hG, hl]; field_simp; ring
  have h6Aux : T * (2 * (2 * s + 1)) / (3 * u) ≤ T * (2 * (2 * s + 1)) / 3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have h7 : 13 * T ≤ G * (2 + 2 / (3 * u)) - 2 * T * (l + s) := by
    have e : G * (2 + 2 / (3 * u)) = 2 * G + G * (2 / (3 * u)) := by ring
    rw [e, h5, hG]
    nlinarith [mul_nonneg (mul_nonneg hT0Aux (by linarith : (0:ℝ) ≤ q - 3))
        (by linarith : (0:ℝ) ≤ s + 1),
      mul_nonneg hT0Aux hs]
  have h8Aux : 13 * T * h ≤ (G * (2 + 2 / (3 * u)) - 2 * T * (l + s)) * h :=
    mul_le_mul_of_nonneg_right h7 hh.le
  have h9Aux : 2 * G * o / r ≤ G * o := by
    rw [div_le_iff₀ hr0]; nlinarith [mul_nonneg hG0Aux ho]
  have h10Aux : 2 * T * (l + s) * o ≤ 3 * G * o := by
    apply mul_le_mul_of_nonneg_right _ ho; rw [hG]; nlinarith
  have h11Core : 12 * G * o ≤ K' * G * o := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hG0Aux) ho
  have e : G * (K' * (h - o) + (1 - 2 / r) * A - N - o) -
      ((K' * G + 2 * T * (l + s)) * (h + o)
        - (T * (l - (s + 1)) - T * l / r) * (q * h - A + o) + h) =
      (c * (q * h + o) - c * A) + (G * ((q - 2 - 1 / u) * h) - G * N) +
      (G * (1 - 2 / r) * (q * h + o) - G * ((q - 2 - 1 / u) * h) - G * o) - 2 * K' * G * o
        - 2 * T * (l + s) * (h + o) - h := by
    rw [hc, hG]; ring
  have hgr : T * ((r - 1) * l - (s + 1) * r) / r = T * (l - (s + 1)) - T * l / r := by
    field_simp; ring
  rw [hgr]
  rw [h3] at e
  have intermediateFieldAux_131 : 8 * h ≤ T * h := mul_le_mul_of_nonneg_right hT hh.le
  linarith
/-- 由多项式不等式推出乘积非负。 -/
private theorem addNonneg_6 {K D g q h o A : ℝ} (hg : 0 ≤ g)
    (hToNatEq : g * (q * h + o) ≤ K * (h + o))
    (hD : 0 ≤ D) (hAddNonneg_2 : 0 ≤ h + o) (hA0Core : 0 ≤ A) :
    0 ≤ (K + D) * (h + o) - g * (q * h - A + o) := by
  have h1 : g * (q * h - A + o) ≤ g * (q * h + o) := mul_le_mul_of_nonneg_left (by linarith) hg
  nlinarith [mul_nonneg hD hAddNonneg_2]
/-- 清分母后证明maxBeta恒等式。 -/
private theorem candidateOrderBound {q r : ℕ} {h o A J : ℝ} (w : IhCases r → ℝ) (hq : 2 ≤ q)
    (hr : 0 < r)
    (hJA : 0 < J) (ho : 0 ≤ o) : maxBeta q r (betaAux q r h o A J w) = (h + o) / J := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have e1 : betaAux q r h o A J w IhCases.polynomialMvPoly_4 = (h + o) / J := by simp [betaAux]
  have e2 : betaAux q r h o A J w IhCases.valuationEqSubring = (h + o) / J := by simp [betaAux]
  have e3A : betaAux q r h o A J w IhCases.beta = (q * h - A + o) / (r * J) := by simp [betaAux]
  have e4 : betaAux q r h o A J w IhCases.sEval = (A + o) / J := by simp [betaAux]
  have hb : ((r : ℝ) * ((q * h - A + o) / (r * J)) + (A + o) / J) / q ≤ (h + o) / J := by
    rw [show (r : ℝ) * ((q * h - A + o) / (r * J)) + (A + o) / J = (q * h + 2 * o) / J by
      field_simp; ring]
    rw [div_div, div_le_div_iff₀ (by positivity) hJA]
    nlinarith [mul_nonneg ho hJA.le]
  rw [maxBeta, e1, e2, e3A, e4, max_eq_left hb, max_self]
/-- 清分母后证明该结论。 -/
theorem maxCandidateOrderUnfold_2 : MaxCandidateOrderInlCond := by
  intro d q t s m κ h o A N w hd hq hh ho hOLeH hA0Core hA hN
  have hr0 : 0 < maxCandidateOrder q t := by unfold maxCandidateOrder; positivity
  have hr2Aux : 2 ≤ maxCandidateOrder q t := by unfold maxCandidateOrder; nlinarith
  have hOneBound_36 : 6 * (s + 1) ≤ cardMaxCandidateOrder s q t := by
    have : 6 * 1 * 1 * (s + 1) ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega
    unfold cardMaxCandidateOrder; omega
  have hslCore : 2 * s + 1 ≤ cardMaxCandidateOrder s q t := by omega
  have hrlCore : (s + 1) * maxCandidateOrder q t ≤ (maxCandidateOrder q t - 1) * cardMaxCandidateOrder s q t := by
    calc (s + 1) * maxCandidateOrder q t ≤ cardMaxCandidateOrder s q t := by
          unfold maxCandidateOrder cardMaxCandidateOrder
          calc (s + 1) * (6 * q * (t + 1)) = 6 * (t + 1) * q * (s + 1) := by ring
            _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr; omega
      _ ≤ (maxCandidateOrder q t - 1) * cardMaxCandidateOrder s q t := Nat.le_mul_of_pos_left _ (by omega)
  have hP : 4 * q ≤ submMaxBeta_2 q m := by unfold submMaxBeta_2; nlinarith
  have hk : 10 * (2 * submMaxBeta_2 q m + 9 * d * q) ≤ arithAbelianHeights_8 s m κ d q t := by
    have hDLtQ : 1 ≤ d * q := by nlinarith
    have h1 : 100 * d * q * submMaxBeta_2 q m ≤ arithAbelianHeights_8 s m κ d q t := by
      unfold arithAbelianHeights_8 cardAux
      calc 100 * d * q * submMaxBeta_2 q m = 100 * d * q * 1 * (submMaxBeta_2 q m + 0 + 0 + 0) := by ring
        _ ≤ _ := by gcongr <;> first | exact Nat.one_le_pow _ _ hr0 | exact Nat.zero_le _
    nlinarith [Nat.mul_le_mul hDLtQ (show 12 ≤ submMaxBeta_2 q m by omega)]
  set l := cardMaxCandidateOrder s q t with hl
  set T : ℝ := (submAux_26 m : ℝ) with hT
  set K' : ℝ := (submMaxBeta_2 q m : ℝ) with hK'
  have hderivPowAt : 8 ≤ T := by rw [hT, submAux_26]; push_cast; nlinarith
                               [sq_nonneg (m : ℝ), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hrR : (maxCandidateOrder q t : ℝ) = 6 * q * ((t : ℝ) + 1) := by rw [maxCandidateOrder]; push_cast; ring
  have logAux_159 : (l : ℝ) = 6 * ((t : ℝ) + 1) * (q + 1) * (s + 1) := by
    rw [hl, cardMaxCandidateOrder]; push_cast; ring
  have hG : (submAux_77 s l m : ℝ) = T * (l - (2 * s + 1)) := by
    rw [submAux_77, Nat.cast_mul, Nat.cast_sub hslCore]; push_cast; ring
  have hg : (submAux_99 (maxCandidateOrder q t) s l m : ℝ) =
      T * ((maxCandidateOrder q t - 1) * l - (s + 1) * maxCandidateOrder q t) := by
    rw [submAux_99, Nat.cast_mul, Nat.cast_sub hrlCore, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ maxCandidateOrder q t)]
    push_cast; ring
  have hK : (submMaxBeta q s l m : ℝ) = K' * (T * (l - (2 * s + 1))) := by rw [submMaxBeta, Nat.cast_mul, hG]
  have hD : (totalDegreeNatDegree s l m : ℝ) = 2 * T * (l + s) := by rw [totalDegreeNatDegree]; push_cast; ring
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hr' : (0 : ℝ) < maxCandidateOrder q t := by exact_mod_cast hr0
  have hJA : 0 < arithAux_25 d q m h := by unfold arithAux_25; positivity
  have hW := candidateOrderBound (h := h) (A := A) w (by omega : 2 ≤ q) hr0 hJA ho
  have hS : inlAux_4 d q (maxCandidateOrder q t) s l m κ
      (betaAux q (maxCandidateOrder q t) h o A (arithAux_25 d q m h) w) 0 =
      d / arithAux_25 d q m h * ((submMaxBeta q s l m + totalDegreeNatDegree s l m) * (h + o)
        - submAux_99 (maxCandidateOrder q t) s l m / (maxCandidateOrder q t : ℝ) * (q * h - A + o)) := by
    rw [inlAux_4, hW]; simp only [betaAux]; simp
    field_simp
  have hltAux : (l : ℝ) ≤ 4 * (l - (2 * s + 1)) := by
    have : ((6 * (s + 1) : ℕ) : ℝ) ≤ l := by exact_mod_cast hOneBound_36
    push_cast at this; linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hT0Aux : (0 : ℝ) ≤ T := by linarith
  have hG0Aux : 0 ≤ T * ((l : ℝ) - (2 * s + 1)) := mul_nonneg hT0Aux (by linarith)
  have hP' : 4 * (q : ℝ) ≤ K' := by rw [hK']; exact_mod_cast hP
  have hgl : (submAux_99 (maxCandidateOrder q t) s l m : ℝ) / maxCandidateOrder q t ≤ T * l := by
    rw [div_le_iff₀ hr']
    have : submAux_99 (maxCandidateOrder q t) s l m ≤ submAux_26 m * (l * maxCandidateOrder q t) := by
      unfold submAux_99
      exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
          (by rw [Nat.mul_comm l]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    have : (submAux_99 (maxCandidateOrder q t) s l m : ℝ) ≤ submAux_26 m * (l * maxCandidateOrder q t) := by exact_mod_cast this
    rw [hT]; linarith
  have hAddEq_138 : 0 ≤ (q : ℝ) * h + o := by positivity
  have hX : 0 ≤ ((submMaxBeta q s l m : ℝ) + totalDegreeNatDegree s l m) * (h + o)
      - submAux_99 (maxCandidateOrder q t) s l m / (maxCandidateOrder q t : ℝ) * (q * h - A + o) := by
    apply addNonneg_6 (by positivity) _ (by positivity) (by positivity) hA0Core
    rw [hK]
    have e1 := mul_le_mul_of_nonneg_right hgl hAddEq_138
    have e2 := mul_le_mul_of_nonneg_right hltAux hT0Aux
    have e3A := mul_le_mul_of_nonneg_right hP' (mul_nonneg hG0Aux hh.le)
    have e4 := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ K' by linarith) (mul_nonneg hG0Aux ho)
    have e5 := mul_le_mul_of_nonneg_right e2 hAddEq_138
    linarith only [e1, e3A, e4, e5]
  refine ⟨by rw [hS]; exact mul_nonneg (by positivity) hX, ?_⟩
  have hValueEqZero_15 : (10 * (2 * K' + 9 * d * q) : ℝ) ≤ arithAbelianHeights_8 s m κ d q t := by
    rw [hK']; exact_mod_cast hk
  have hPowEqOneLePow_4 : 1 / (arithAbelianHeights_8 s m κ d q t : ℝ) ≤ d / arithAux_25 d q m h * h := by
    rw [show (d : ℝ) / arithAux_25 d q m h * h = 1 / (10 * (2 * K' + 9 * d * q)) by
      unfold arithAux_25; rw [hK']; field_simp]
    exact one_div_le_one_div_of_le (by positivity) hValueEqZero_15
  have hAddEqBy_68 : 3 * (K' * (T * (l - (2 * s + 1)))) * o ≤ h := by
    rw [hK] at hOLeH; linarith only [hOLeH, mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) ho]
  have key := addBound_416 (u := (t : ℝ) + 1) hderivPowAt hq' hs0
      (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
    hrR logAux_159 hP' hh ho hAddEqBy_68 hA hN
  have hDMemJ : 0 ≤ (d : ℝ) / arithAux_25 d q m h := by positivity
  have keyA := mul_le_mul_of_nonneg_left key hDMemJ
  rw [hS, hK, hD, hG, hg]
  calc _ ≤ (d : ℝ) / arithAux_25 d q m h * ((K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o) -
          T * ((maxCandidateOrder q t - 1) * l - (s + 1) * maxCandidateOrder q t) / maxCandidateOrder q t * (q * h - A + o)) +
          d / arithAux_25 d q m h * h := by gcongr
    _ = (d : ℝ) / arithAux_25 d q m h * ((K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o) -
          T * ((maxCandidateOrder q t - 1) * l - (s + 1) * maxCandidateOrder q t) / maxCandidateOrder q t *
              (q * h - A + o) + h) := by ring
    _ ≤ _ := keyA
    _ = _ := by ring
end Arithmetic.HomogSquarefreeCond
end
end
end

/- P.M81492 -/
/- 分离数域次数、判别式与显式常数的贡献。 -/
section
noncomputable section
namespace APF.PPM.WCP.SigDep
open MvPolynomial WVD
section opTgt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ} {a a' b b' : WittVector p S}
/-- 汇集base、diff等数据。 -/
structure SuccH (Φ : WVD.MulSubgroups S) (m : ℕ) (a b : WittVector p S) : Prop where
  base : AnalyticAtH Φ 0 m b
  diff : AnalyticAtH Φ (-1) m (a - b)
/-- 化简后证明AnalyticAtH。 -/
theorem SuccH.left (hm : Monotone Φ.F) (h : SuccH Φ m a b) : AnalyticAtH Φ 0 m a := by
  simpa using (h.diff.mono hm (by norm_num : (-1 : ℤ) ≤ 0)).add h.base
/-- 整理多项式得SuccH。 -/
theorem SuccH.midFldGt (h : SuccH Φ m a b) (h' : SuccH Φ m a' b') : SuccH Φ m (a - a') (b - b') := by
  refine ⟨by simpa [sub_eq_add_neg] using h.base.add h'.base.exAlgClos, ?_⟩
  have : a - a' - (b - b') = a - b + -(a' - b') := by ring
  rw [this]
  exact h.diff.add h'.diff.exAlgClos
/-- 整理多项式得SuccH。 -/
theorem SuccH.mul (hm : Monotone Φ.F) (h : SuccH Φ m a b) (h' : SuccH Φ m a' b') : SuccH Φ m (a * a') (b * b') := by
  refine ⟨(h.base.mul h'.base).ofeqA (by simp), ?_⟩
  have : a * a' - b * b' = (a - b) * a' + b * (a' - b') := by ring
  rw [this]
  exact ((h.diff.mul (h'.left hm)).ofeqA (by simp)).add ((h.base.mul h'.diff).ofeqA (by simp))
/-- 用归纳法证明SuccH。 -/
theorem SuccH.pow (hm : Monotone Φ.F) (h : SuccH Φ m a b) (e : ℕ) : SuccH Φ m (a ^ e) (b ^ e) := by
  induction e with
  | zero => exact ⟨by simpa using AnalyticAtH.ackMem, by simpa using AnalyticAtH.aevalIff⟩
  | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul hm h
end opTgt
/-- 取evalIffEval为![![1, 0, 1] v, 4, 5]。 -/
def evalIffEval (v : Fin 3) : Fin 3 → Fin 7 := ![![1, 0, 1] v, 4, 5]
/-- 取differentiableOnE为![0, 1]。 -/
def differentiableOnE : Fin 2 → Fin 7 := ![0, 1]
/-- 由revert推出evalIffEval不等。 -/
theorem parNeZero (v k : Fin 3) : evalIffEval v k ≠ 6 := by revert v k; decide
/-- 由revert推出differentiableOnE不等。 -/
theorem revertAckMembershipNe (k : Fin 2) : differentiableOnE k ≠ 6 := by revert k; decide
/-- 由revert推出属于ackMem。 -/
theorem ackMembershipMembership (v k : Fin 3) : evalIffEval v k ∈ ackMem := by revert v k; decide
/-- 由revert推出属于ackMem。 -/
theorem ackMembershipMembership_2 (k : Fin 2) : differentiableOnE k ∈ ackMem := by revert k; decide
/-- 由ite_eq_right推出depAux_17恒等式。 -/
theorem nEq_31 {n : ℕ} {l : Fin 7} (h : l ≠ 6) : depAux_17 n l = n := ite_eq_right h
/-- 由整数约束推出和式的上界。 -/
theorem addBound_93 (m : ℕ) (l : Fin 7) : depAux_17 (m + 1) l ≤ m + 1 := by unfold depAux_17; split_ifs <;> omega
/-- 由nEq_31推出depA恒等式。 -/
theorem nEqEq_2 (n : ℕ) (v k : Fin 3) : depA 3 n k = depAux_17 n (evalIffEval v k) := (nEq_31 (parNeZero v k)).symm
/-- 由nEq_31推出depA恒等式。 -/
theorem nEqEq (n : ℕ) (k : Fin 2) : depA 2 n k = depAux_17 n (differentiableOnE k) := (nEq_31 (revertAckMembershipNe k)).symm
section ring
variable {A B : Type} [CommRing A] [CommRing B] (v : Fin 3) (e : ℕ)
/-- 逐点定义singleAux。 -/
def singleAux (w : Fin 7 → A) (k : Fin 2) : A := sig v e (fun i => w (evalIffEval v i)) (differentiableOnE k)
/-- 化简后证明sig恒等式。 -/
theorem sigE (f : A →+* B) (z : Fin 3 → A) (k : Fin 2) :
    f (sig v e z (differentiableOnE k)) = sig v e (fun i => f (z i)) (differentiableOnE k) := by
  fin_cases v <;> fin_cases k <;> simp [sig, differentiableOnE]
/-- 由sigE推出singleAux恒等式。 -/
theorem singleEq_83 (f : A →+* B) (w : Fin 7 → A) (k : Fin 2) : f (singleAux v e w k) = singleAux v e (fun l => f (w l)) k :=
  sigE v e f _ k
/-- 逐点验证singleAux恒等式。 -/
theorem singleEqSig (z : Fin 3 → A) (k : Fin 2) : singleAux v e (sig v e z) k = sig v e z (differentiableOnE k) := by
  have : (fun i => sig v e z (evalIffEval v i)) = z := by
    funext i
    fin_cases v <;> fin_cases i <;> rfl
  rw [singleAux, this]
end ring
section lmIff
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ} (v : Fin 3) (e : ℕ)
/-- 由整数约束推出AnalyticAtH。 -/
theorem sigAux_3 (hm : Monotone Φ.F) {z : Fin 3 → WittVector p S} (hz : ∀ i, AnalyticAtH Φ 1 m (z i)) (k : Fin 2) :
    AnalyticAtH Φ (e + 1 : ℕ) m (sig v e z (differentiableOnE k)) := by
  have h0 : AnalyticAtH Φ (e + 1 : ℕ) m (z 0) := (hz 0).mono hm (by omega)
  have h1 : AnalyticAtH Φ (e + 1 : ℕ) m (z 1 ^ e * z 2) := (((hz 1).pow e).mul (hz 2)).ofeqA (by simp)
  have h2 : AnalyticAtH Φ (e + 1 : ℕ) m (z 1 ^ e * z 2 - z 0) := by rw [sub_eq_add_neg]; exact h1.add h0.exAlgClos
  fin_cases v <;> fin_cases k
  · exact h1
  · exact h0
  · exact h0
  · exact h1
  · exact h2
  · exact h0
/-- 由h0推出SuccH。 -/
theorem sigAux_4 (hm : Monotone Φ.F) {z z' : Fin 3 → WittVector p S} (hz : ∀ i, SuccH Φ m (z i) (z' i)) (k : Fin 2) :
    SuccH Φ m (sig v e z (differentiableOnE k)) (sig v e z' (differentiableOnE k)) := by
  have h0 := hz 0
  have h1 := ((hz 1).pow hm e).mul hm (hz 2)
  have h2 := h1.midFldGt h0
  fin_cases v <;> fin_cases k
  · exact h1
  · exact h0
  · exact h0
  · exact h1
  · exact h2
  · exact h0
end lmIff
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)
variable (p K m) in
/-- 逐点定义srMem。 -/
def srMem : Pt p (Fin 2) (psIdl K (depAux_17 (m + 1))) :=
  fun k => aevalId p (depAux_17 (m + 1)) K (differentiableOnE k) - singleAux v e (aevalId p (depAux_17 (m + 1)) K) k
variable (K m) in
/-- 由rename构造fIff。 -/
def fIff : psIdl K (depA 3 (m + 1)) →ₐ[K] psIdl K (depAux_17 (m + 1)) := rename (elimInrDep2 (evalIffEval v) (nEqEq_2 (m + 1) v))
/-- 逐点验证fIff恒等式。 -/
theorem fIffEqSingle (Q : psIdl K (depA 2 (m + 1))) :
    fIff K m v (ev K _ (sigA p K m v e) Q) = ev K _ (singleAux v e (aevalId p (depAux_17 (m + 1)) K)) Q := by
  rw [sfE]
  congr 2
  funext k
  have hx : sigA p K m v e k = sig v e (aevalId p (depA 3 (m + 1)) K) (differentiableOnE k) := by fin_cases k <;> rfl
  rw [Pt.map, hx, sigE, singleAux]
  congr 1
  funext i
  exact wittEqEval (nEqEq_2 (m + 1) v) i
/-- 化简后证明AnalyticAtH。 -/
theorem univGt {l : Fin 7} (hl : l ≠ 6) :
    AnalyticAtH (dep4 p (depAux_17 (m + 1)) K (m + 1) Finset.univ) 1 m (aevalId p (depAux_17 (m + 1)) K l) := by
  simpa [nEq_31 hl] using depMem3 (p := p) (dep := depAux_17 (m + 1)) (K := K) (n := m + 1) Finset.univ l m
/-- 由sigAux_3推出AnalyticAtH。 -/
theorem depUniv_3 (k : Fin 2) : AnalyticAtH (dep4 p (depAux_17 (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m
    (singleAux v e (aevalId p (depAux_17 (m + 1)) K) k) :=
  sigAux_3 v e monotoneDep (fun i => univGt (parNeZero v i)) k
/-- 由整数约束推出AnalyticAtH。 -/
theorem depUniv_2 (k : Fin 2) :
    AnalyticAtH (dep4 p (depAux_17 (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m (srMem p K m v e k) := by
  rw [srMem, sub_eq_add_neg]
  exact ((univGt (revertAckMembershipNe k)).mono monotoneDep (by omega)).add (depUniv_3 v e k).exAlgClos
/-- 由整数约束推出SuccH。 -/
theorem depAckMembership_2 (y : Pt p (Fin 7) K) {l : Fin 7} (hl : l ≠ 6) (hl' : l ∈ ackMem) :
    SuccH (dep10 (depAux_17 (m + 1)) K (m + 1) ackMem y) m (aevalId p (depAux_17 (m + 1)) K l)
      (Pt.map (C : K →+* psIdl K (depAux_17 (m + 1))) y l) := by
  refine ⟨AnalyticAtH.coeffEqSupp (algebraMapMemDep_2 y) (y l), ?_⟩
  simpa [nEq_31 hl, hl'] using depMem9 (dep := depAux_17 (m + 1)) (n := m + 1) ackMem y l (m := m)
    (by rw [nEq_31 hl]; omega)
/-- 改写后证明AnalyticAtH。 -/
theorem depAckMembership (z : Fin 3 → ℤ) (k : Fin 2) :
    AnalyticAtH (dep10 (depAux_17 (m + 1)) K (m + 1) ackMem (wittVec2 p K (sig v e z))) (-1) m (srMem p K m v e k) := by
  set y := wittVec2 p K (sig v e z) with hy
  have h1 := depAckMembership_2 (m := m) y (revertAckMembershipNe k) (ackMembershipMembership_2 k)
  have h2 := sigAux_4 v e (monotoneDep_2 y) (fun i => depAckMembership_2 (m := m) y (parNeZero v i) (ackMembershipMembership v i)) k
  have h3 := (h1.midFldGt h2).diff
  have h4 : singleAux v e (Pt.map (C : K →+* psIdl K (depAux_17 (m + 1))) y) k = Pt.map (C : K →+* psIdl K (depAux_17 (m + 1))) y (differentiableOnE k) := by
    rw [hy, Pt.wittVecE4]
    have := singleEq_83 v e (Int.castRingHom (WittVector p (psIdl K (depAux_17 (m + 1))))) (sig v e z) k
    rw [singleEqSig] at this
    exact this.symm
  rw [singleAux] at h4
  rwa [h4, sub_self, sub_zero] at h3
/-- 逐点验证和式恒等式。 -/
theorem aevalEqEqSupport (P : psIdl K (depA 2 (m + 1))) :
    ev K _ (fun k => aevalId p (depAux_17 (m + 1)) K (differentiableOnE k)) P = ∑ I ∈ (isRelBind p _ K P).support,
      fIff K m v (ev K _ (sigA p K m v e) (D p K I P)) * ev K _ (srMem p K m v e) (monomial I 1) := by
  have : (fun k => aevalId p (depAux_17 (m + 1)) K (differentiableOnE k)) = singleAux v e (aevalId p (depAux_17 (m + 1)) K) + srMem p K m v e := by
    funext k; simp [srMem]
  rw [this, eval10 _ _ P subset_rfl]
  simp only [fIffEqSingle]
/-- 整理多项式得属于smDep。 -/
theorem fIffMemSubmDep {P : psIdl K (depA 2 (m + 1))} {δ : ℝ} (hδ : P ∈ smDep p _ K 1 δ) (I : ProjH (depA 2 (m + 1))) :
    fIff K m v (ev K _ (sigA p K m v e) (D p K I P)) * ev K _ (srMem p K m v e) (monomial I 1) ∈
      smDep p (depAux_17 (m + 1)) K 1 ((e + 1) * δ) := by
  classical
  have h1 := depMemDep (addBound_93 m) (depUniv_3 v e) (depMem I hδ)
  have hI : (monomial I 1 : psIdl K (depA 2 (m + 1))) ∈ smDep p _ K 1 (idlEqP p 1 I) :=
    depIffSupp.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  have h2 := depMemDep (addBound_93 m) (depUniv_2 v e) hI
  rw [fIffEqSingle]
  convert mulDep h1 h2 using 2
  push_cast; ring
/-- 由qDep2推出属于smDep4。 -/
theorem subringMembershipMemSubmDep (z : Fin 3 → ℤ) {θ : ℝ} {I : ProjH (depA 2 (m + 1))} (hI : θ < idlEqP p 1 I) :
    ev K _ (srMem p K m v e) (monomial I 1) ∈ smDep4 _ K (wittVec2 p K (sig v e z)) (valLtOne2 ackMem) θ :=
  qDep2 (depMemSubmDep_5 (addBound_93 m) (depAckMembership v e z) I) hI
end APF.PPM.WCP.SigDep
end
end

/- P.M87969 -/
/- 逐个消去维特坐标，控制导数理想与加权次数。 -/
section
noncomputable section
namespace APF.PPM.WCP.SigDep
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)
variable (m) in
/-- 取elimInr_9为⟨(4, 0), Nat.succ_pos m⟩。 -/
def elimInr_9 : inrE (depAux_17 (m + 1)) := ⟨(4, 0), Nat.succ_pos m⟩
variable (p K m) in
/-- 用幂运算定义stabRenaming。 -/
def stabRenaming : psIdl K (depAux_17 (m + 1)) := X (elimInr_9 m) ^ p ^ m - X (elimInr_5 (m + 1))
/-- 清分母后证明幂为一。 -/
theorem elimInrEqOne_2 : ((p ^ m : ℕ) : ℝ) * natBd p (elimInr_9 m) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : natBd p (elimInr_9 m) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1) := rfl
  rw [this]
  push_cast
  field_simp
  ring
/-- 改写后证明和式为一。 -/
theorem elimInrEqOne : natBd p (elimInr_5 (m + 1)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : natBd p (elimInr_5 (m + 1)) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 1 := rfl
  rw [this, div_self (pow_ne_zero _ hp)]
/-- 由sub_mem推出属于smDep2。 -/
theorem matrixZModMemSubmDep_2 {ω : Fin 7 → ℝ} (h4 : ω 4 = 1) (h6Aux : ω 6 = 1) : stabRenaming p K m ∈ smDep2 p _ K ω 1 := by
  refine sub_mem ?_ ?_
  · have := depDep2 (p := p) (K := K) (ω := ω) (elimInr_9 m) (p ^ m)
    rwa [show ω (elimInr_9 m).1.1 = 1 from h4, one_mul, elimInrEqOne_2] at this
  · have := depDep2 (p := p) (K := K) (ω := ω) (elimInr_5 (m + 1)) 1
    rwa [show ω (elimInr_5 (m + 1)).1.1 = 1 from h6Aux, elimInrEqOne, pow_one, Nat.cast_one, mul_one, mul_one] at this
/-- 由depDep2推出属于smDep2。 -/
theorem elimInrMemSubmDep_2 {ω : Fin 7 → ℝ} (h6Aux : ω 6 = 1) (k : ℕ) :
    (X (elimInr_5 (m + 1)) ^ k : psIdl K (depAux_17 (m + 1))) ∈ smDep2 p _ K ω k := by
  have := depDep2 (p := p) (K := K) (ω := ω) (elimInr_5 (m + 1)) k
  rwa [show ω (elimInr_5 (m + 1)).1.1 = 1 from h6Aux, elimInrEqOne, mul_one, mul_one] at this
/-- 改写后证明algIndepEqZero恒等式。 -/
theorem depEq_35 {ι : Type} {dep : ι → ℕ} (y : ι → ℤ) (w : inrE dep) (h : w.1.2 = 0) :
    algIndepEqZero dep K (wittVec2 p K y) (X w) = C (y w.1.1 : K) + X w := by
  have hX : (aevalId p dep K w.1.1).coeff w.1.2 = X w := by rw [← depEqCoeff (K := K), depEqQ]
  rw [algIndepEqZero, depEqCoeff, ← hX, h, Pi.add_apply, WittVector.add_coeff_zero, Pt.map, WittVector.map_coeff, wittVecE8]
/-- 整理多项式得algIndepEqZero恒等式。 -/
theorem wittVectorEqMatrixZMod [CharP K p] (z : Fin 3 → ℤ) : algIndepEqZero _ K (wittVec2 p K (sig v e z)) (stabRenaming p K m) = stabRenaming p K m := by
  have hz : ((z 1 : ℤ) : K) ^ p ^ m = z 1 := map_intCast (iterateFrobenius K p m) (z 1)
  have h4 : algIndepEqZero _ K (wittVec2 p K (sig v e z)) (X (elimInr_9 m)) = C (z 1 : K) + X (elimInr_9 m) := depEq_35 (sig v e z) _ rfl
  have h6Aux : algIndepEqZero _ K (wittVec2 p K (sig v e z)) (X (elimInr_5 (m + 1))) = C (z 1 : K) + X (elimInr_5 (m + 1)) :=
    depEq_35 (sig v e z) _ rfl
  rw [stabRenaming, map_sub, map_pow, h4, h6Aux, add_pow_char_pow, ← map_pow, hz]
  ring
/-- 改写后证明属于smDep4。 -/
theorem matrixZModMemSubmDep [CharP K p] (z : Fin 3 → ℤ) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    stabRenaming p K m ^ i ∈ smDep4 _ K (wittVec2 p K (sig v e z)) (valLtOne2 ackMem) θ := by
  show algIndepEqZero _ K (wittVec2 p K (sig v e z)) (stabRenaming p K m ^ i) ∈ smDep7 p _ K (valLtOne2 ackMem) θ
  rw [map_pow, wittVectorEqMatrixZMod]
  have h := matrixZModMemSubmDep_2 (p := p) (K := K) (m := m) (ω := valLtOne2 ackMem) (by simp [valLtOne2, ackMem]) (by simp [valLtOne2, ackMem])
  exact qDep2 (qDep5 (powDep2 h i)) (by simpa using hi)
/-- 分情形证明属于Fin。 -/
theorem split [CharP K p] {g θ N : ℝ} {k : ℕ} (hk : g + θ < k) {B : psIdl K (depAux_17 (m + 1))}
    (hB : X (elimInr_9 m) ^ (p ^ m * k) * B ∈ smDep5 p _ K N) :
    X (elimInr_9 m) ^ (p ^ m * k) * B ∈ ((⨅ z : Fin 3 → ℤ, smDep4 _ K (wittVec2 p K (sig v e z)) (valLtOne2 ackMem) θ) ⊓ smDep5 p _ K N) ⊔
      (smDep7 p _ K (valLtOne2 {6}) g ⊓ smDep5 p _ K N) := by
  have hB' : B ∈ smDep6 p _ K 1 (N - k) := by
    have := qMemSubmDep_10 hB
    rwa [Pi.one_apply, one_mul, Nat.cast_mul, mul_right_comm, elimInrEqOne_2, one_mul] at this
  have hx : (X (elimInr_9 m) ^ p ^ m : psIdl K (depAux_17 (m + 1))) = stabRenaming p K m + X (elimInr_5 (m + 1)) := by rw [stabRenaming, sub_add_cancel]
  rw [pow_mul, hx, add_pow, Finset.sum_mul]
  refine sum_mem fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hN : stabRenaming p K m ^ i * X (elimInr_5 (m + 1)) ^ (k - i) * B ∈ smDep5 p _ K N := by
    have h := mulDep3 (powDep2 (matrixZModMemSubmDep_2 (p := p) (K := K) (m := m) (ω := 1) rfl rfl) i) (elimInrMemSubmDep_2 rfl (k - i))
    convert mulMemDep_9 (qDep h) hB' using 2
    rw [Nat.cast_sub hik]; ring
  by_cases hθ : θ < i
  · refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, hN⟩
    rw [mul_assoc]
    exact mulDep5 (valNonneg21 _) (matrixZModMemSubmDep v e z hθ) _
  · refine Submodule.mem_sup_right ⟨?_, hN⟩
    rw [mul_comm (stabRenaming p K m ^ i), mul_assoc]
    refine mulSmDep (valNonneg21 _) (qDep2 (qDep5 (elimInrMemSubmDep_2 (by simp [valLtOne2]) (k - i))) ?_) _
    rw [Nat.cast_sub hik]
    linarith [not_lt.1 hθ]
omit [Fact p.Prime] in
/-- 由rename_X推出fIff恒等式。 -/
theorem fIffEqElimInr : fIff K m v (X (succPos m)) = X (elimInr_9 m) := rename_X _ _
/-- 改写后证明elimInr_9。 -/
theorem elimInrDvdFIff {A : psIdl K (depA 3 (m + 1))} {s : ℝ} (hA : A ∈ sm101 p K m s) :
    X (elimInr_9 m) ^ (p ^ m * ⌊s⌋₊) ∣ fIff K m v A := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← fIffEqElimInr v, ← map_pow]
  refine map_dvd _ (powDvdA2 fun a ha => ?_)
  have h1 : s ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := hA ha
  have h2 : (⌊s⌋₊ : ℝ) ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m :=
    (Nat.cast_le.2 (Nat.floor_mono h1)).trans (Nat.floor_le (by positivity))
  rw [le_div_iff₀ (by positivity), mul_comm] at h2
  exact_mod_cast h2
end APF.PPM.WCP.SigDep
end
end

/- P.M96923 -/
/- 逐个消去维特坐标，控制导数理想与加权次数。 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)
/-- 由ev构造supId。 -/
def supId : psIdl K (depA 2 (m + 1)) →ₐ[K] psIdl K (depAux_17 (m + 1)) :=
  ev K _ ![aevalId p (depAux_17 (m + 1)) K 0, aevalId p (depAux_17 (m + 1)) K 1]
/-- 用下确界定义submAux_314。 -/
def submAux_314 (v : Fin 3) (e : ℕ) (θ : ℝ) : Submodule K (psIdl K (depAux_17 (m + 1))) :=
  ⨅ z : Fin 3 → ℤ, smDep4 _ K (wittVec2 p K (sig v e z)) (valLtOne2 ackMem) θ
/-- 用下确界定义submAux_210。 -/
def submAux_210 (v : Fin 3) (θ : ℝ) : Submodule K (psIdl K (depAux_17 (m + 1))) :=
  ⨅ z : Fin 2 → ℤ, smDep4 _ K (wittVec2 p K (univToList_2 v z)) (valLtOne2 Finset.univ) θ
variable {p K m}
omit [Fact p.Prime] in
/-- 逐点验证supId恒等式。 -/
private theorem supEqEqAevalEq : supId p K m = ev K _ fun k => aevalId p (depAux_17 (m + 1)) K (SigDep.differentiableOnE k) := by
  rw [supId]
  congr 1
  funext k
  fin_cases k <;> rfl
/-- 逐点验证属于smDep。 -/
theorem supEq_7 {ω : Fin 7 → ℝ} {γ : ℝ} {P : psIdl K (depA 2 (m + 1))} (h : P ∈ smDep p _ K ![ω 0, ω 1] γ) :
    supId p K m P ∈ smDep p _ K ω γ := by
  have hω : ![ω 0, ω 1] = fun k => ω (SigDep.differentiableOnE k) := by funext k; fin_cases k <;> rfl
  rw [supEqEqAevalEq, SigDep.evalEqRename (SigDep.nEqEq (m + 1))]
  exact SigDep.renameSmDep _ (hω ▸ h)
/-- 分情形证明属于submAux_314。 -/
theorem supEqMemSubm [CharP K p] {v : Fin 3} {e : ℕ} (he : 1 ≤ e) {g₀ g θ δ ρ N : ℝ} {P : psIdl K (depA 2 (m + 1))}
    {R : psIdl K (depAux_17 (m + 1))} (hP : P ∈ sm122 p K m v e g₀) (hδ : P ∈ smDep p _ K 1 δ) (hR : R ∈ smDep p _ K 1 ρ)
    (hθ : 0 ≤ θ) (hg : g + θ + (e + m + 1) * θ + 1 ≤ g₀) (hN : (e + 1) * δ + ρ < N) :
    supId p K m P * R ∈ (submAux_314 p K m v e θ ⊓ smDep5 p _ K N) ⊔ (smDep7 p _ K (valLtOne2 {6}) g ⊓ smDep5 p _ K N) := by
  rw [supEqEqAevalEq, SigDep.aevalEqEqSupport v e, Finset.sum_mul]
  refine sum_mem fun I _ => ?_
  have hdegAux := SigDep.qDep3 (mulDep (SigDep.fIffMemSubmDep v e hδ I) hR) hN
  by_cases hI : θ < idlEqP p 1 I
  ·
    refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, hdegAux⟩
    rw [mul_comm (SigDep.fIff K m v _), mul_assoc]
    exact mulDep5 (SigDep.valNonneg21 _) (SigDep.subringMembershipMemSubmDep v e z hI) _
  ·
    obtain ⟨B, hB⟩ := SigDep.elimInrDvdFIff v (smIffSig.1 hP I)
    have hk : g + θ < ⌊g₀ - (e + m + 1) * idlEqP p 1 I⌋₊ := by
      have h1 : (e + m + 1 : ℝ) * idlEqP p 1 I ≤ (e + m + 1) * θ :=
        mul_le_mul_of_nonneg_left (not_lt.1 hI) (by positivity)
      linarith [Nat.sub_one_lt_floor (g₀ - (e + m + 1) * idlEqP p 1 I)]
    rw [hB, mul_assoc, mul_assoc] at hdegAux ⊢
    exact SigDep.split v e hk hdegAux
end APF.PPM.WCP
end
end

/- P.M67784 -/
/- 估计数域上用消失条件构造的格表达式。 -/
section
noncomputable section
namespace APF.PPM.WCP.SuppWt
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω ω' : ι → ℝ} {γ γ' : ℝ} {Q R : psIdl K dep}
/-- 由depIffSupp4.2推出属于smDep6。 -/
theorem qMemSubmDep_11 (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ smDep6 p dep K ω' γ) : Q ∈ smDep6 p dep K ω γ' :=
  depIffSupp4.2 fun a ha => ((suppLeSumLe hω a).trans_lt (depIffSupp4.1 h a ha)).trans_le hγ
/-- 由depIffSupp3.2推出属于smDep3。 -/
theorem qDep5 (h : Q ∈ smDep2 p dep K ω γ) : Q ∈ smDep3 p dep K ω γ :=
  depIffSupp3.2 fun a ha => (depIffSupp2.1 h a ha).ge
/-- 由depIffSupp3.2推出属于smDep3。 -/
theorem qMemSubmDep_13 (hω : ∀ l, 0 ≤ ω l) (Q : psIdl K dep) : Q ∈ smDep3 p dep K ω 0 :=
  depIffSupp3.2 fun a _ => degNonneg hω a
/-- 化简后证明属于smDep2。 -/
theorem depMembership_12 (ω : ι → ℝ) (v : inrE dep) : (X v : psIdl K dep) ∈ smDep2 p dep K ω (ω v.1.1 * natBd p v) :=
  depIffSupp2.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    simp [this, idlEqP, Finsupp.weight_apply]
variable [DecidableEq ι]
/-- 由valLtOne2推出valLtOne2的上界。 -/
theorem unfoldLe_3 (T : Finset ι) (l : ι) : valLtOne2 T l ≤ (1 : ι → ℝ) l := by
  unfold valLtOne2; split_ifs <;> norm_num
section point
variable {d m : ℕ}
/-- 改写后证明属于Φ.F。 -/
theorem depMemFinsupp {S : Type} [CommRing S] [Algebra K S] {Φ : WVD.MulSubgroups S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p (Fin d) S} {g : ℤ} (hz : ∀ l, WVD.AnalyticAtH Φ g m (z l))
    (I : ProjH (depA d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (domDeg p I l : ℤ)) :=
  depMem7 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]
/-- 整理多项式得和式恒等式。 -/
private theorem sumEqMul_5 (g : ℤ) (I : ProjH (depA d (m + 1))) :
    ((g * ∑ l, (domDeg p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * idlEqP p 1 I := by
  rw [depE]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring
/-- 改写后证明属于smDep。 -/
theorem depMemSubmDep_13 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p (Fin d) (psIdl K dep)} {g : ℤ}
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p dep K (m + 1) T) g m (z l)) (I : ProjH (depA d (m + 1))) (c : K) :
    ev K _ z (monomial I c) ∈ smDep p dep K (valLtOne2 T) (g * idlEqP p 1 I) := by
  rw [← sumEqMul_5]
  exact qDep4 hn (depMemFinsupp (Φ := dep4 p dep K (m + 1) T) (WVD.monotoneMvP _)
    (fun c => WVD.mvPMem _ c) hz I c)
/-- 改写后证明属于smDep。 -/
theorem depMemDep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p (Fin d) (psIdl K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p dep K (m + 1) T) g m (z l)) {A : psIdl K (depA d (m + 1))}
    (hA : A ∈ smDep p _ K 1 γ) : ev K _ z A ∈ smDep p dep K (valLtOne2 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => qMemDep2 (fun _ => le_rfl) ?_ (depMemSubmDep_13 hn hz a _)
  exact mul_le_mul_of_nonneg_left (depIffSupp.1 hA a ha) (by exact_mod_cast hg)
/-- 改写后证明属于smDep4。 -/
theorem monomialMemSubmDep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : Pt p ι K} {z : Pt p (Fin d) (psIdl K dep)}
    (hz : ∀ l, WVD.AnalyticAtH (dep10 dep K (m + 1) T y) (-1) m (z l)) {I : ProjH (depA d (m + 1))} (hI : γ < idlEqP p 1 I) :
    ev K _ z (monomial I 1) ∈ smDep4 dep K y (valLtOne2 T) γ := by
  have h := depMemFinsupp (K := K) (Φ := dep10 dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WVD.monotoneMvP _ hxy hP)
    (fun c => by
      show algIndepEqZero dep K y (algebraMap K _ c) ∈ (WVD.mvP14 K _).F 0
      rw [AlgHom.commutes]
      exact WVD.mvPMem _ c) hz I 1
  rw [neg_mul] at h
  have h' := depDep7 hn h
  rw [sumEqMul_5, Int.cast_one, one_mul] at h'
  exact qDep2 hI h'
end point
end APF.PPM.WCP.SuppWt
end
end

/- P.M14841 -/
/- 在维特坐标中验证消失条件与加权次数界。 -/
section
noncomputable section
namespace Arithmetic.A
open APF.PPM.WCP MvPolynomial Arithmetic.modularCard
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : Pt p κ (psIdl K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → psIdl K fun _ : ι => n}
/-- 由hQ推出smDep的上界。 -/
theorem submDepBound_4 {ω : ι → ℝ} {a b : ℝ} (h : a ≤ b) :
    smDep p (fun _ : ι => n) K ω a ≤ smDep p (fun _ : ι => n) K ω b := by
  intro Q hQ
  exact depIffSupp.2 fun x hx => (depIffSupp.1 hQ x hx).trans h
/-- 由2推出乘积的上界。 -/
theorem mulLeAdd_48 {ω : ι → ℝ} {a b : ℝ} :
    smDep p (fun _ : ι => n) K ω a * smDep p (fun _ : ι => n) K ω b ≤
            smDep p (fun _ : ι => n) K ω (a + b) :=
  Submodule.mul_le.2 fun _ hQ _ hR => mulDep hQ hR
/-- 由2推出乘积的上界。 -/
theorem mulBoundAux_241 {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)
/-- 改写后证明属于Arithmetic.null。 -/
theorem xMemArith_3 {j : ℕ} {x : psIdl K fun _ : ι => n} (h1 : x ∈ smDep p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ smDep p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U j) *
      smDep p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)
/-- 用归纳法证明属于Arithmetic.null。 -/
theorem arithMembership {d kkA : ℕ} (F : ℕ → psIdl K fun _ : ι => n) (hd : 1 ≤ d) (hk : 2 * kkA ≤ k)
    (h0 : F 0 ∈ (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) * smDep p (fun _ : ι => n) K 1
        (kkA : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔
      Submodule.span K {F j}) * smDep p (fun _ : ι => n) K 1 (kkA : ℝ))
    (hdegAux : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ smDep p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ smDep p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ Arithmetic.null p K n k rr τ γ U (d + 1) := by
  have hkkCore : (kkA : ℝ) ≤ k := by exact_mod_cast (by omega : kkA ≤ k)
  have h2 : (kkA : ℝ) + kkA ≤ k := by exact_mod_cast (by omega : kkA + kkA ≤ k)
  have hD : smDep p (fun _ : ι => n) K 1 (kkA : ℝ) ≤ smDep p (fun _ : ι => n) K 1 (k : ℝ) :=
      submDepBound_4 hkkCore
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hjd
      obtain ⟨hd1Core, hd2Core⟩ := hdegAux (j + 1) (by omega) hjd
      refine xMemArith_3 hd1Core hd2Core fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤
          Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : sm15 p K n k rr ≤
          Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_right.trans le_sup_left
      have hC : Arithmetic.null p K n k rr τ γ U (j + 1) ≤
          Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * smDep p (fun _ : ι => n) K 1 (kkA : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1)) *
            smDep p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤
              (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) * smDep p (fun _ : ι => n) K 1
                  (kkA : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * smDep p (fun _ : ι => n) K 1 (kkA : ℝ)
              ≤ (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) * smDep p (fun _ : ι => n) K 1
                  (kkA : ℝ) *
                  smDep p (fun _ : ι => n) K 1 (kkA : ℝ) := mulBoundAux_241 hs0 le_rfl
            _ = (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) *
                (smDep p (fun _ : ι => n) K 1 (kkA : ℝ) *
                  smDep p (fun _ : ι => n) K 1 (kkA : ℝ)) := mul_assoc _ _ _
            _ ≤ _ := mulBoundAux_241 (sup_le hC hB) (mulLeAdd_48.trans (submDepBound_4 h2))
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U
                  (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact mulBoundAux_241 hs1 hD
      have hallAux : (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Submodule.span K {F j}) *
          smDep p (fun _ : ι => n) K 1 (kkA : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1)) *
            smDep p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (mulBoundAux_241 hA hD) (mulBoundAux_241 hB hD)) hF
      exact hallAux (hs j (by omega) f)
  exact key d hd le_rfl
end
end Arithmetic.A
end
end
