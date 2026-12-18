import Conjectures.Goldbach.AlreadSumProduct.AbcStatementSettings
import Conjectures.Goldbach.AlreadSumProduct.DivisorialForms
import Conjectures.Goldbach.AlreadSumProduct.CharacteristicPElimination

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

/-! 在正特征下利用权与次数逐步消元。计算素理想的重数及其在扩域中的变化。 -/

/- P.M98485 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.Core
open APF APF.PPM.WCP MvPolynomial NumberField IsDedekindDomain
/-- 取值为 HeightOneSpectrum (𝓞 L)。 -/ abbrev PrA (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)
section
variable {L : Type} [Field L] [NumberField L]
/-- 取值为 -WithZero.log (w.valuation L y)。 -/ def valIdL (w : PrA L) (y : L) : ℤ := -WithZero.log (w.valuation L y)
/-- 规定 q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal。 -/ def Over (w : PrA L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal
/-- 用整数阶数定义 pMemIdeal。 -/ def pMemIdeal (w : PrA L) (q : ℕ) (y : L) : ℝ := (valIdL w y : ℝ) / (valIdL w (q : L) : ℝ)
/-- 规定 w.valuation L (g y - y) < 1。 -/ def ValCond_2 (w : PrA L) (g : L ≃ₐ[ℚ] L) : Prop := ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1
/-- 规定 g y = y。 -/ def ValSubringIdealCond (w : PrA L) (y : L) : Prop := ∀ g, ValCond_2 w g → g y = y
end
/-- 用多元多项式定义 polynomialAlgNumbers。 -/ def polynomialAlgNumbers {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)
/-- 取值为 a.eval₂ (polynomialAlgNumbers c x) Θ。 -/ def sub4 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (polynomialAlgNumbers c x) Θ
/-- 规定 a.coeff j = b.coeff j。 -/ def rowAux {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop := ∀ j < n, a.coeff j = b.coeff j
/-- 要求存在 H 使 H ≠ 0。 -/ def ValSMon {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ CharZeroH κ m J H ∧ aeval t H = 0
/-- 给出代入值的等价表达式。 -/ def SubfieldIsUnitCond (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n) (R : psIdl (ResGeo.PFC p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S) (y : Pt p ζ S),
    IsUnit ((aeval x D).coeff 0) → (∀ w, rowAux n (aeval x D * y w) (aeval x (b w))) →
    ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ = (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ y R
/-- 规定给定约束下非零消失多项式的存在性。 -/ def MvPolyClsCond (σ ν ζ φ : Type) (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (t : σ ⊕ ν → ℚ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
    (cls : Nat.Primes → φ) (M : ℤ), J₀ ≤ J → (∀ l, Height.logHeight₁ (t l) ≤ k * J) → CharZeroH k Q J D → (∀ f w, CharZeroH k Q J (b f w)) →
    aeval t D ≠ 0 → (∀ f, t (.inr (bi f)) ≠ 0) →
    (∀ (q : Nat.Primes) w, 0 ≤ padicValRat q (aeval t (b (some (cls q)) w) / aeval t D)) →
    (∀ w, Q * Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J) →
    J / k ≤ (∑ᶠ q : Nat.Primes, (padicValRat q (t (.inr (bi (some (cls q))))) : ℝ) * Real.log (q : ℕ)) -
      Real.log |(t (.inr (bi none)) : ℝ)| →
    M ≠ 0 → intHt M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
      ∃ (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n) (R : Option φ → psIdl (ResGeo.PFC p) fun _ : ζ => n), Q₀ ≠ 0 ∧
        Q₀ ∈ smDep p _ _ 1 k ∧ ∀ f, R f ∈ smDep p _ _ 1 k ∧ SubfieldIsUnitCond p n D (b f) (bi f) Q₀ (R f)) →
    ValSMon κ m J fun l => t (.inl l)
/-- 要求存在满足所列约束的 κ。 -/ def submodSubmod_2 : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q, MvPolyClsCond σ ν ζ φ n k κ m J₀ Q
/-- 汇集 D、W 等数据。 -/ structure AlgA (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  polyMvP : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  idealMvPolynomial : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  zzA : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  multiplicityLeMul : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (idealMvPolynomial f i).Monic
namespace AlgA
variable {γ σ ν η ζ φ : Type} (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)
/-- 规定所列各项导数条件。 -/ def ValConj : Prop := ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (polynomialAlgNumbers c x 𝒜.D) → sub4 c x Θ 𝒜.W = 0 →
  IsUnit (sub4 c x Θ (Polynomial.derivative 𝒜.W)) ∧ ∀ f i, sub4 c x (sub4 c x Θ (𝒜.polyMvP f i)) (𝒜.idealMvPolynomial f i) = 0
/-- 给出代入值的等价表达式。 -/ def FpDual (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n)
    (R : psIdl (ResGeo.PFC p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S) (Θ : WittVector p S) (Y : η → S)
    (Z : Pt p ζ S) (β : S), IsUnit ((polynomialAlgNumbers c x 𝒜.D).coeff 0) → rowAux n (sub4 c x Θ 𝒜.W) 0 →
    (∀ i, (polynomialAlgNumbers c x 𝒜.D).coeff 0 * Y i = (sub4 c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, rowAux n (polynomialAlgNumbers c x 𝒜.D * Z i) (sub4 c x (sub4 c x Θ (𝒜.polyMvP f i)) (𝒜.zzA f i))) →
    (polynomialAlgNumbers c x 𝒜.D).coeff 0 * β = (sub4 c x Θ (𝒜.be f)).coeff 0 →
    ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R
variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)
/-- 由 t 构造 homCoords。 -/ def homCoords (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] : σ ⊕ ν → L := fun l => (t l : L)
/-- 用商定义 eisensteinSeriesUpperHalfPlane。 -/ def eisensteinSeriesUpperHalfPlane (f : φ) (i : η) : L := sub4 c (homCoords t L) ϑ (𝒜.y f i) / polynomialAlgNumbers c (homCoords t L) 𝒜.D
/-- 用商定义 toSubmodAlg。 -/ def toSubmodAlg (f : φ) : L := sub4 c (homCoords t L) ϑ (𝒜.be f) / polynomialAlgNumbers c (homCoords t L) 𝒜.D
/-- 由 sub4 构造 nodeA。 -/ def nodeA (f : φ) (i : ζ) : L := sub4 c (homCoords t L) ϑ (𝒜.polyMvP f i)
/-- 用商定义 toSubmodAux。 -/ def toSubmodAux (f : φ) (i : ζ) : L := sub4 c (homCoords t L) (𝒜.nodeA c t ϑ f i) (𝒜.zzA f i) / polynomialAlgNumbers c (homCoords t L) 𝒜.D
end AlgA
/-- 要求存在满足条件的自然数 C。 -/ def AlgInfinitePlaceCond : Prop :=
  ∀ (δ n : ℕ), 0 < n → ∃ C : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ) (infPlace k : ℕ), 0 < k → 𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.idealMvPolynomial f i).natDegree ≤ δ) →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J → (∀ g, Q * intHt (c g) ≤ J) → 𝒜.ValConj c →
      (∀ l, Height.logHeight₁ (t l) ≤ k * J) → polynomialAlgNumbers c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.idealMvPolynomial f i).map (polynomialAlgNumbers c t)).Separable) →
      M ≠ 0 → intHt M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
        (w : Nat.Primes → PrA L) (τ : L →+* ℂ), Nat.card (L ≃ₐ[ℚ] L) ≤ δ → (𝒜.W.map (polynomialAlgNumbers c (AlgA.homCoords t L))).Splits →
        (∀ f i, ((𝒜.idealMvPolynomial f i).map (polynomialAlgNumbers c (AlgA.homCoords t L))).Splits) → sub4 c (AlgA.homCoords t L) ϑ 𝒜.W = 0 → (∀ f, 𝒜.toSubmodAlg c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.eisensteinSeriesUpperHalfPlane c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.toSubmodAux c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.multiplicityLeMul (cls q) = false → δ < (q : ℕ) ∧ ∀ i, ValSubringIdealCond (w q) (𝒜.nodeA c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.eisensteinSeriesUpperHalfPlane c t ϑ 𝒜.inf i)‖) ≤ J) → (∀ i, Q * Real.log (max 1 ‖τ (𝒜.toSubmodAux c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (pMemIdeal (w q) q (𝒜.toSubmodAlg c t ϑ (cls q)) - 1 - if 𝒜.multiplicityLeMul (cls q) then (C * (infPlace + 1) : ℝ) else 0) *
          Real.log (q : ℕ)) - Real.log ‖τ (𝒜.toSubmodAlg c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n) (R : φ → psIdl (ResGeo.PFC p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ smDep p _ _ 1 k ∧ ∀ f, R f ∈ smDep p _ _ 1 k ∧
              R f ∈ smDep p _ _ (Sum.elim 0 1) infPlace ∧ 𝒜.FpDual c p n f Q₀ (R f)) →
        ValSMon κ m J fun l => t (.inl l)
/-- 汇集 dl、W 等数据。 -/ structure BinGauss (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  primrecGtUnpair2 : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  finrankBound_2 : ∀ β, rk β ≤ s
  finiteDimensionalLePow : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
namespace BinGauss
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (c : γ → ℤ)
/-- 由 elim 构造 arg。 -/ def arg {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S := fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)
/-- 规定所列各项导数条件。 -/ def ValConj : Prop := ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S), IsUnit (polynomialAlgNumbers c T 𝓜.dl) →
  sub4 c T Θ 𝓜.W = 0 → (∀ f, polynomialAlgNumbers c T 𝓜.dl * v f = sub4 c T Θ (𝓜.el f)) →
  IsUnit (sub4 c T Θ (Polynomial.derivative 𝓜.W)) ∧
  (∀ f, v f * v (𝓜.inv f) = 1 ∧ sub4 c T (sub4 c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
  (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.primrecGtUnpair2 𝓜.root) = ∏ i, T i ∧
  ∀ β ≠ 𝓜.root, polynomialAlgNumbers c (𝓜.arg v β) (𝓜.P β) = 0 ∧ v (𝓜.u β) * polynomialAlgNumbers c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
    v (𝓜.u' β) * polynomialAlgNumbers c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
    v (𝓜.primrecGtUnpair2 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) = -(v (𝓜.primrecGtUnpair2 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
variable {L : Type} [Field L] [NumberField L]
/-- 用商定义 val。 -/ def val (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  sub4 c (fun i => (t i : L)) ϑ (𝓜.el f) / polynomialAlgNumbers c (fun i => (t i : L)) 𝓜.dl
open Classical in
/-- 区分条件成立与否，分段定义 inlEqOne。 -/ def inlEqOne (t : Fin s → ℚ) (ϑ : L) (w : PrA L) (β : B) : ℝ := if ∀ i, w.valuation L (𝓜.val c t ϑ (𝓜.fr β i)) = 1 then 0 else 1
end BinGauss
/-- 要求存在满足所列约束的 κ。 -/ def ModelHeightCond : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (k : ℕ), 0 < s → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J → (∀ g, Q * intHt (c g) ≤ J) → 𝓜.ValConj c →
      (∀ i, Height.logHeight₁ (t i) ≤ k * J) → polynomialAlgNumbers c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (polynomialAlgNumbers c t)).Separable) →
      E ≠ 0 → Q * intHt E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → PrA L) (β : Nat.Primes → B)
        (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k → (𝓜.W.map (polynomialAlgNumbers c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (polynomialAlgNumbers c fun i => (t i : L))).Splits) → sub4 c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, ValSubringIdealCond (w q) (𝓜.val c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (pMemIdeal (w q) q (𝓜.val c t ϑ (𝓜.primrecGtUnpair2 (β q))) - 𝓜.inlEqOne c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.val c t ϑ (𝓜.primrecGtUnpair2 βi))‖ →
        ValSMon κ m J t
end Arithmetic.submoduleMatrix.Core
end
end

/- P.M99312 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.RationalPointAux
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}
/-- 由 psIdl 构造 MatCoeffCarrier。 -/ abbrev MatCoeffCarrier (ι : Type) : Type := psIdl K fun _ : ι => n
/-- 用维特向量定义 mvPolyWittVector。 -/ def mvPolyWittVector {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S := eval₂Hom (WittVector.map (algebraMap K S)) x
/-- 用代入值定义 pull。 -/ def pull {σ ι : Type} (e : σ → ι) : MatCoeffCarrier K n σ →ₐ[K] MatCoeffCarrier K n ι := ev K _ fun s => aevalId p _ K (e s)
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
/-- 用维特向量定义 rel。 -/ def rel : Pt p β (MatCoeffCarrier K n (α ⊕ β)) := fun l =>
  mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) den * aevalId p _ K (.inr l) - mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) (num l)
/-- 用维特向量定义 aevalEqInl。 -/ def aevalEqInl : MatCoeffCarrier K n (α ⊕ β) := (mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) den).coeff 0 ^ p ^ (n - 1)
/-- 规定 ev K _ x A = 0。 -/ def EvalCond (A : MatCoeffCarrier K n (α ⊕ β)) : Prop := ∀ (S : Type) [Field S] [Algebra K S] (x : Pt p (α ⊕ β) S),
  (mvPolyWittVector p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, mvPolyWittVector p K (x ∘ .inl) den * x (.inr l) = mvPolyWittVector p K (x ∘ .inl) (num l)) → ev K _ x A = 0
/-- 用下确界定义 maxIdealId。 -/ def maxIdealId {ι κ : Type} (t : ℝ) (k : ℕ) (r : Pt p κ (MatCoeffCarrier K n ι)) : Submodule K (MatCoeffCarrier K n ι) :=
  (smDep3 p (fun _ : κ => n) K 1 t ⊓ smDep p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap
/-- 要求存在 B 等，使所列约束同时成立。 -/ def WittVectorCoeffCond : Prop := ∀ {ι : Type} (c : ℕ) (Dv : WittVector p (MatCoeffCarrier K n ι)), 0 < n → Dv.coeff 0 ≠ 0 →
  (∀ j < n, Dv.coeff j ∈ smDep p _ K 1 (c * (p : ℝ) ^ (j + 1) / p ^ n)) →
  ∀ E : WittVector p (FractionRing (MatCoeffCarrier K n ι)), WittVector.map (algebraMap _ _) Dv * E = 1 → ∀ j < n,
    ∃ B ∈ smDep p (fun _ : ι => n) K 1 (n * c * (p : ℝ) ^ (j + 1) / p ^ n),
      algebraMap _ _ (Dv.coeff 0 ^ (n * p ^ j)) * E.coeff j = algebraMap _ _ B
/-- 要求存在满足所列约束的 T。 -/ def CharZeroIsAlgClosedCond_16 [Fintype α] [Fintype β] : Prop := ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  aevalEqInl p K n (β := β) den ≠ 0 → ∃ T : MatCoeffCarrier K n (α ⊕ β) →ₗ[K] MatCoeffCarrier K n (α ⊕ β),
    (∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A) ∧ T 1 = aevalEqInl p K n den ^ (n * t) ∧
    (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ smDep p _ K τ γ →
      T A ∈ smDep p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
    ∀ (b : ℕ) A, t ≤ b → A ∈ smDep p _ K 1 b → EvalCond p K n den num A →
      aevalEqInl p K n den ^ (n * (b - t)) * T A ∈ maxIdealId p K n t b (rel p K n den num) * smDep p _ K 1 (b + n * c * b : ℕ)
/-- 规定 D p K I A 属于右端集合。 -/ def MvPolyWittVectorCond : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
  (I : ProjH fun _ : ι => n) (A : MatCoeffCarrier K n ι), (∀ i, (F i).totalDegree ≤ c) →
  A ∈ maxIdealId p K n t k (fun i => mvPolyWittVector p K (aevalId p _ K) (F i)) * smDep p _ K 1 b →
  D p K I A ∈ maxIdealId p K n (t - idlEqP p 1 I) k (fun i => mvPolyWittVector p K (aevalId p _ K) (F i)) * smDep p _ K 1 (b + c * k)
/-- 规定所列各项维特向量条件。 -/ def MvPolyWittVectorCond_2 : Prop := ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ) (A : MatCoeffCarrier K n ι)
  (I : ProjH fun _ : ι => n), 0 < n → F.totalDegree ≤ c → idlEqP p 1 I < e →
  let g := (mvPolyWittVector p K (aevalId p _ K) F).coeff 0 ^ p ^ (n - 1)
  g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', idlEqP p 1 I' ≤ idlEqP p 1 I ∧ x = D p K I' (g * A)} * smDep p _ K 1 (c * e : ℕ) ∧
  ∀ (a : ℕ) (b : ℝ), A ∈ smDep p _ K 1 b → D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * smDep p _ K 1 (b + c * e)
/-- 规定所列各项维特向量条件。 -/ def InjectiveSubmodDepCond : Prop := ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
  (∀ (τ : ι → ℝ) γ A, A ∈ smDep p _ K (τ ∘ e) γ → pull p K n e A ∈ smDep p _ K τ γ) ∧
  (∀ I, ∃ I', idlEqP p 1 I' = idlEqP p 1 I ∧ ∀ A, pull p K n e (D p K I A) = D p K I' (pull p K n e A)) ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (x : Pt p ι S) A, ev K _ x (pull p K n e A) = ev K _ (x ∘ e) A) ∧
  (∀ h, pull p K n e (grpOver p _ K h) = grpOver p _ K (rename e h)) ∧
  ∀ {κ κ' : Type} (e' : κ → κ') (r : Pt p κ (MatCoeffCarrier K n σ)) (r' : Pt p κ' (MatCoeffCarrier K n ι)) (k : ℕ), Function.Injective e' →
    (∀ i, rowAux n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) →
    (sm15 p K n k r).map (pull p K n e).toLinearMap ≤ sm15 p K n k r'
/-- 要求存在满足所列约束的 R'。 -/ def AvoidsCenters : Prop := ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : MatCoeffCarrier K n ζ), 0 < n → R ∈ smDep p _ K 1 k →
  ∃ R' : MatCoeffCarrier K n (Option ζ), R' ∈ smDep2 p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra K S] (x : Pt p (Option ζ) S) (y : Pt p ζ S), (x none).coeff 0 ≠ 0 →
      (∀ w, x (some w) = x none * y w) → ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
/-- 用多项式取值定义 aevalEqInl_2。 -/ def aevalEqInl_2 (a : α) : MatCoeffCarrier K n (α ⊕ β) := (aevalId p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)
/-- 汇集 deg、loc 等数据。 -/ structure DegSubmodDepLocDenData {σ φ : Type} (e : σ → α) (u : φ → α) (k : ℕ) (P : MatCoeffCarrier K n (α ⊕ β)) : Prop where
  deg : P ∈ smDep p _ K 1 k
  loc : ∀ f, ∃ R ∈ smDep p _ K 1 k, EvalCond p K n den num (P - aevalEqInl_2 p K n (u f) * R)
  top : ∃ (Q : MatCoeffCarrier K n σ) (γ : ℝ) (A : MatCoeffCarrier K n α) (j : ℕ), j ≤ k ∧ Q ≠ 0 ∧ Q ∈ smDep2 p _ K 1 γ ∧ γ ≤ k ∧ A ∈ smDep p _ K 1 k ∧
    EvalCond p K n den num (aevalEqInl p K n den ^ j * pull p K n (fun s => .inl (e s)) Q - pull p K n .inl A * P)
/-- 汇集 deg、tau 等数据。 -/ structure SubmodDegSubmodDepDenData {σ φ : Type} (e : σ → α) (u : φ → α) (a t κ E k' : ℕ) (P : MatCoeffCarrier K n (α ⊕ β))
    (𝒳 : Submodule K (MatCoeffCarrier K n (α ⊕ β))) : Prop where
  deg : 𝒳 ≤ smDep p _ K 1 k'
  tau : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ → P ∈ smDep p _ K τ γ → 𝒳 ≤ smDep p _ K τ (a * γ + t₀ * t)
  loc : ∀ f, ∀ X ∈ 𝒳, ∃ B ∈ smDep p _ K 1 k', aevalEqInl_2 p K n (u f) ^ a * B ∈ smDep p _ K 1 k' ∧
    aevalEqInl p K n den ^ E * (X - aevalEqInl_2 p K n (u f) ^ a * B) ∈ sm15 p K n k' (rel p K n den num) * smDep p _ K 1 k'
  top : ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    aevalEqInl p K n den ^ E * grpOver p _ K (rename (fun s => Sum.inl (e s)) h) ∈
      (𝒳 ⊔ sm15 p K n k' (rel p K n den num)) * smDep p _ K 1 k'
end
/-- 要求存在满足条件的自然数 t。 -/ def PrimeCharPCond_148 : Prop := ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : MatCoeffCarrier K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    aevalEqInl p K n (β := β) den ≠ 0 → DegSubmodDepLocDenData p K n den num e u k P → ∃ 𝒳, SubmodDegSubmodDepDenData p K n den num e u a t κ E k' P 𝒳
/-- 取值为 MvPolynomial.map (Int.castRingHom _) F。 -/ abbrev up (p : ℕ) [Fact p.Prime] {α : Type} (F : MvPolynomial α ℤ) : MvPolynomial α (WittVector p (ResGeo.PFC p)) :=
  MvPolynomial.map (Int.castRingHom _) F
/-- 要求存在满足所列约束的 κ。 -/ def IntegerPointTransfer : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
      (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
      (∀ l, intHt (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → CharZeroH k Q J den → (∀ l, CharZeroH k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, intHt (z (.inl (u f))) / J → M ≠ 0 → intHt M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ smDep p _ (ResGeo.PFC p) τ γ,
        DegSubmodDepLocDenData p (ResGeo.PFC p) n (up p den) (fun l => up p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ CharZeroH κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0
/-- 规定所列各项维特向量条件。 -/ def BallEtaleSizedIteratesData : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
  (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)),
    CharZeroIsAlgClosedCond_16 p K n den num) ∧ MvPolyWittVectorCond p K n ∧ MvPolyWittVectorCond_2 p K n ∧ InjectiveSubmodDepCond p K n ∧ AvoidsCenters p K n
/-- 规定条件 PrimeCharPCond_148。 -/ def CardCondSubmodSubmod : Prop := BallEtaleSizedIteratesData → PrimeCharPCond_148
/-- 规定条件 IntegerPointTransfer。 -/ def BirationalDataCond : Prop := CardCond_11 → NumFieldLogCond_5 → BallEtaleSizedIteratesData → PrimeCharPCond_148 → IntegerPointTransfer
/-- 规定条件 submodSubmod_2。 -/ def SubmodSubmodCond_5 : Prop := BallEtaleSizedIteratesData → IntegerPointTransfer → submodSubmod_2
end Arithmetic.submoduleMatrix.RationalPointAux
end
end

/- P.M93139 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.Core
/-- 规定条件 AlgInfinitePlaceCond。 -/ def SubmodSubmodCond_6 : Prop := submodSubmod_2 → AlgInfinitePlaceCond
/-- 规定条件 ModelHeightCond。 -/ def PrimeCharPCond_165 : Prop :=
  (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], Arithmetic.submoduleMatrix.elim2.ChartVanishingPolynomial p K) → AlgInfinitePlaceCond → ModelHeightCond
/-- 规定条件 AbcStatement.SharpInequalityAtCond。 -/ def AbcStatementCond : Prop := ModelHeightCond → AbcStatement.SharpInequalityAtCond
end Arithmetic.submoduleMatrix.Core
end
end

/- P.M34589 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
/-- 用有限和定义 wittVector_15。 -/ def wittVector_15 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) : WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k
/-- 用单项式权重定义 depAux_2。 -/ def depAux_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : ProjH dep) : ℕ := Finsupp.weight (fun v : inrE dep => p ^ v.1.2) I
/-- 由 depBd4 构造 depAux_30。 -/ def depAux_30 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) : Finset (ProjH dep) :=
  (depBd4 (p := p) (dep := dep) b).toFinset
/-- 由 depAux_30 构造 depAux_20。 -/ def depAux_20 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) : Finset (ProjH dep) :=
  (depAux_30 p dep t).filter fun I => idlEqP p 1 I < t
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
/-- 用有限和定义 supportCoeff_11。 -/ def supportCoeff_11 {ζ : Type} (k : ℕ) (R : MatCoeffCarrier K n ζ) : MatCoeffCarrier K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((aevalId p (fun _ : Option ζ => n) K none).coeff 0 ^ (n * (p ^ (n - 1) * k - depAux_2 p a)) *
    ev K _ (fun w => aevalId p (fun _ : Option ζ => n) K (some w) * wittVector_15 n (aevalId p (fun _ : Option ζ => n) K none))
      (monomial a 1))
end
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
/-- 用子模定义 submodAux_193。 -/ def submodAux_193 {ι : Type} (T : MatCoeffCarrier K n ι →ₗ[K] MatCoeffCarrier K n ι) (θ a : ℕ) (P : MatCoeffCarrier K n ι) : Submodule K (MatCoeffCarrier K n ι) :=
  Submodule.span K {x | ∃ I : ProjH fun _ : ι => n, idlEqP p 1 I ≤ (θ : ℝ) - 1 ∧ x = D p K I (T (P ^ (a + θ)))}
variable {α β : Type} (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
/-- 汇集 pull、one 等数据。 -/ structure PullInlDenDepData (T : MatCoeffCarrier K n (α ⊕ β) →ₗ[K] MatCoeffCarrier K n (α ⊕ β)) (c θ : ℕ) : Prop where
  pull : ∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A
  one : T 1 = aevalEqInl p K n (β := β) den ^ (n * θ)
  deg : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ smDep p _ K τ γ →
    T A ∈ smDep p _ K τ (γ + t₀ * ((n * c + c + 1) * θ : ℕ))
  maxIdealId : ∀ (b : ℕ) A, θ ≤ b → A ∈ smDep p _ K 1 b → EvalCond p K n den num A →
    aevalEqInl p K n (β := β) den ^ (n * (b - θ)) * T A ∈ maxIdealId p K n θ b (rel p K n den num) * smDep p _ K 1 (b + n * c * b : ℕ)
end
/-- 取值为 2 * s * (n - 1) + 1。 -/ def arithmeticSubmodMatrix_29 (s n : ℕ) : ℕ := 2 * s * (n - 1) + 1
/-- 取值为 n * ((a + θ) * (k + 1)) * θ。 -/ def arithmeticSubmodMatrix_14 (n k θ a : ℕ) : ℕ := n * ((a + θ) * (k + 1)) * θ
/-- 用积定义 arithmeticSubmodMatrix_6。 -/ def arithmeticSubmodMatrix_6 (n k θ a : ℕ) : ℕ :=
  (k + 2) * ((a + θ) * (k + 1) * (n * k + 1)) + a + (a + θ) * k + (n * k + k + 2) * θ
/-- 用积定义 arithmeticSubmodMatrix_17。 -/ def arithmeticSubmodMatrix_17 (n k θ a : ℕ) : ℕ := (n + 1) * ((a + θ) * (k * k + 2 * k + 1)) * θ
/-- 用积定义 arithmeticSubmodMatrix_16。 -/ def arithmeticSubmodMatrix_16 (n k θ a : ℕ) : ℕ := (k + 2) * (2 * n * k + 2) * ((a + θ) * (k * k + 2 * k + 1))
/-- 取值为 (a + θ) * k + (n * k + k + 1) * θ。 -/ def arithmeticSubmodMatrix_13 (n k θ a : ℕ) : ℕ := (a + θ) * k + (n * k + k + 1) * θ
/-- 要求存在 h 等，使所列约束同时成立。 -/ def PrimeCharPCond_46 (S N₁ κ : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : psIdl K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ smDep2 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ grpOver p dep K h ∈ idealDep p (2 * S) Q
end Arithmetic.submoduleMatrix.ConstSaturation
end
end

/- P.M43053 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.IntegerPointTransfer
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.RationalPointAux
/-- 规定给定元素属于指定的滤过层。 -/ def PrimeCharPCond_35 : Prop := BallEtaleSizedIteratesData → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c e θ b : ℕ) (A C Y : MatCoeffCarrier K n (α ⊕ β))
  (I : ProjH fun _ : α ⊕ β => n), 0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → C ∈ smDep p _ K 1 b →
  aevalEqInl p K n den ^ e * A - C * Y ∈ maxIdealId p K n (θ + 1 : ℕ) b (rel p K n den num) * smDep p _ K 1 b → idlEqP p 1 I ≤ θ →
  aevalEqInl p K n den ^ (e * (θ + 1)) * D p K I A ∈
    (Submodule.span K {x | ∃ I', idlEqP p 1 I' ≤ θ ∧ x = D p K I' Y} ⊔ sm15 p K n b (rel p K n den num)) *
      smDep p _ K 1 ((c + 2) * b + c * e * (θ + 1) : ℕ)
/-- 按构造子分别给出 maximalEqLog 的值。 -/ def maximalEqLog {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1
/-- 规定 ℓ 属于右端集合。 -/ def PrimeSubmodCond_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι κ φ : Type) (n k k' : ℕ) (r : Pt p κ (MatCoeffCarrier K n ι))
  (τ : ι → ℝ) (γ : ℕ → ℝ) (v a g h t w ℓ : MatCoeffCarrier K n ι) (u : φ → MatCoeffCarrier K n ι) (𝒳 : Submodule K (MatCoeffCarrier K n ι)), 2 * k + 2 ≤ k' → 1 ≤ k →
  v - (1 + a * g) ∈ sm15 p K n k r * smDep p _ K 1 k → a ∈ smDep p _ K 1 1 → g ∈ smDep p _ K 1 k → t ∈ smDep p _ K 1 1 →
  w ∈ smDep p _ K 1 1 → h ∈ smDep p _ K 1 k → ℓ ∈ smDep p _ K 1 1 → ℓ ∈ smDep p _ K τ (γ 2) → 𝒳 ≤ smDep p _ K 1 k → 𝒳 ≤ smDep p _ K τ (γ 1) →
  (∀ f, ∀ X ∈ 𝒳, ∃ B ∈ smDep p _ K 1 k, X - u f * B ∈ smDep p _ K 1 k ∧ X - u f * B ∈ smDep p _ K τ (γ 0) ∧
    g * (X - u f * B) ∈ sm15 p K n k r * smDep p _ K 1 k) →
  g * h ∈ (𝒳 ⊔ sm15 p K n k r) * smDep p _ K 1 k → ℓ - (t * h + v * w) ∈ sm15 p K n k r →
  ℓ ∈ null p K n k' r τ γ (maximalEqLog v u) 3
/-- 规定所列各项维特坐标条件。 -/ def PrimeCharPCond_76 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] (n : ℕ), 0 < n →
  (∀ F : MvPolynomial ι ℤ, grpOver p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) F) =
    (aeval (aevalId p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1)) ∧
  (∀ (κ : Type) (r : Pt p κ (MatCoeffCarrier K n ι)) (k : ℕ) (i : κ), 1 ≤ k → (r i).coeff 0 ^ p ^ (n - 1) ∈ sm15 p K n k r) ∧
  (∀ (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ), 0 ≤ t₀ → (∀ l ∈ F.vars, τ l ≤ t₀) →
    grpOver p (fun _ : ι => n) K F ∈ smDep p _ K τ (t₀ * F.totalDegree)) ∧
  ∀ (F : MvPolynomial ι K) (z : ι → ℤ), ev K _ (wittVec2 p K z) (grpOver p (fun _ : ι => n) K F) = eval (fun l => (z l : K)) F
/-- 要求存在 a 使 0 < 1 + a * d ^ E。 -/ def MvPolyTotalDegreeCond_27 : Prop := ∀ (d : ℤ) (E : ℕ) (X : ℝ), d ≠ 0 → 0 ≤ X →
  ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ intHt (1 + a * d ^ E) ∧ intHt (1 + a * d ^ E) ≤ X + E * intHt d + 2 ∧ intHt a ≤ X + 1
/-- 限制 intHt (eval z F) 的上界。 -/ def MvPolyTotalDegreeCond_23 : Prop := ∀ (ι : Type) [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) (k : ℕ) (A B : ℝ), F.totalDegree ≤ k →
  0 ≤ A → 0 ≤ B → (∀ a, intHt (F.coeff a) ≤ A) → (∀ l, intHt (z l) ≤ B) → intHt (eval z F) ≤ A + k * B + k * Fintype.card ι
/-- 由 a 构造 DegreeMvPolyCarrier。 -/ abbrev DegreeMvPolyCarrier (σ : Type) (κ : ℕ) : Type := {a : σ →₀ ℕ // a.degree = κ}
/-- 要求存在 J₀ 等，使所列约束同时成立。 -/ def MvPolyIsHomogCond_22 : Prop := NumFieldLogCond_5 → ∀ (σ : Type) [Fintype σ] (κ m k : ℕ), 0 < m → ∃ (J₀ C : ℕ) (_ : Fintype (DegreeMvPolyCarrier σ κ))
  (_ : DecidableEq (DegreeMvPolyCarrier σ κ)), ∀ (J : ℝ) (x : σ → ℤ) (v : ℤ), J₀ ≤ J → (∀ s, intHt (x s) ≤ k * J) → 0 < v → (κ * k + 2) * J ≤ intHt v →
    (¬ ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ CharZeroH κ m J H ∧ eval x H = 0) →
    ∃ (t : DegreeMvPolyCarrier σ κ → ℤ) (w y : DegreeMvPolyCarrier σ κ → DegreeMvPolyCarrier σ κ → ℤ), (∀ b i, y b i = t b * eval x (monomial i.1 1) + v * w b i) ∧
      (Matrix.of y).det ≠ 0 ∧ intHt (Matrix.of y).det ≤ C * intHt v ∧
      ∀ b i, intHt (y b i) ≤ intHt v - J / (4 * m) ∧ intHt (t b) ≤ intHt v ∧ intHt (w b i) ≤ intHt v
/-- 要求存在 H 使 H ≠ 0。 -/ def DenMvPolyCond_8 (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
    (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
    (∀ l, intHt (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → CharZeroH k Q J den → (∀ l, CharZeroH k Q J (num l)) →
    eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
    (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
    0 ≤ γ → γ + 1 / k ≤ ∑ f, intHt (z (.inl (u f))) / J → M ≠ 0 → intHt M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ smDep p _ (ResGeo.PFC p) τ γ,
      DegSubmodDepLocDenData p (ResGeo.PFC p) n (up p den) (fun l => up p (num l)) e u k P) →
    ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ CharZeroH κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0
/-- 要求存在满足所列约束的 𝒳。 -/ def PrimeCharPCond_163 (s n k t a κ E k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : MatCoeffCarrier K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    aevalEqInl p K n (β := β) den ≠ 0 → DegSubmodDepLocDenData p K n den num e u k P → ∃ 𝒳, SubmodDegSubmodDepDenData p K n den num e u a t κ E k' P 𝒳
/-- 要求存在 t 等，使所列约束同时成立。 -/ def MvPolyIsHomogCond_79 (σ : Type) [Fintype σ] (κ m k J₀ C : ℕ) [Fintype (DegreeMvPolyCarrier σ κ)] [DecidableEq (DegreeMvPolyCarrier σ κ)] : Prop :=
  ∀ (J : ℝ) (x : σ → ℤ) (v : ℤ), J₀ ≤ J → (∀ s, intHt (x s) ≤ k * J) → 0 < v → (κ * k + 2) * J ≤ intHt v →
    (¬ ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ CharZeroH κ m J H ∧ eval x H = 0) →
    ∃ (t : DegreeMvPolyCarrier σ κ → ℤ) (w y : DegreeMvPolyCarrier σ κ → DegreeMvPolyCarrier σ κ → ℤ), (∀ b i, y b i = t b * eval x (monomial i.1 1) + v * w b i) ∧
      (Matrix.of y).det ≠ 0 ∧ intHt (Matrix.of y).det ≤ C * intHt v ∧
      ∀ b i, intHt (y b i) ≤ intHt v - J / (4 * m) ∧ intHt (t b) ≤ intHt v ∧ intHt (w b i) ≤ intHt v
/-- 用α定义 SACarrier。 -/ abbrev SACarrier (α β σ : Type) (κ : ℕ) : Type := (α ⊕ β) ⊕ (Fin 3 ⊕ DegreeMvPolyCarrier σ κ ⊕ DegreeMvPolyCarrier σ κ × DegreeMvPolyCarrier σ κ ⊕ DegreeMvPolyCarrier σ κ × DegreeMvPolyCarrier σ κ)
/-- 用β定义 subalgebraAux_9。 -/ abbrev subalgebraAux_9 (β σ : Type) (κ : ℕ) : Type := β ⊕ (Fin 2 ⊕ DegreeMvPolyCarrier σ κ × DegreeMvPolyCarrier σ κ)
/-- 用幂定义 arithmeticSubmodMatrix_24。 -/ def arithmeticSubmodMatrix_24 (k κ E k' m C a : ℕ) : ℕ :=
  (C + 1) * (k + 1) ^ 2 * (k * k' + κ * k + E * (k ^ 2 + 2) + k + 4) + 4 * m + 2 * (k' + E + κ + 1) + a + 2
/-- 规定 DenMvPolyCond_8 的适用条件。 -/ def MulEqCardCond : Prop := BallEtaleSizedIteratesData → PrimeSubmodCond_5 → PrimeCharPCond_76 → MvPolyTotalDegreeCond_27 → MvPolyTotalDegreeCond_23 →
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k t κ E k' m J₁ C₁ mulEq_70 mulEq_1577 AevalEqSubmodSystem : ℕ)
    [Fintype (DegreeMvPolyCarrier σ κ)] [DecidableEq (DegreeMvPolyCarrier σ κ)], 0 < n → 0 < k → 0 < m →
    PrimeCharPCond_163 (Fintype.card σ) n k t (k * (k * t + 1)) κ E k' → MvPolyIsHomogCond_79 σ κ m k J₁ C₁ →
    NumFieldMvPolyCond_109 (SACarrier α β σ κ) (subalgebraAux_9 β σ κ) (Option φ) n 3 mulEq_70 mulEq_1577 AevalEqSubmodSystem → arithmeticSubmodMatrix_24 k κ E k' m C₁ (k * (k * t + 1)) ≤ mulEq_70 →
    DenMvPolyCond_8 α β σ φ n k κ m (mulEq_1577 + J₁ + k * Fintype.card α + 4 * AevalEqSubmodSystem + 1) (2 * AevalEqSubmodSystem + 1)
/-- 规定条件 BirationalDataCond。 -/ def ArithSubmodMatrixCond_23 : Prop := PrimeSubmodCond_5 → PrimeCharPCond_76 → MvPolyTotalDegreeCond_27 → MvPolyTotalDegreeCond_23 → MvPolyIsHomogCond_22 → BirationalDataCond
/-- 用有限和定义 hom。 -/ def hom {ι : Type} (k : ℕ) (F : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ a ∈ F.support, monomial (a.mapDomain some + Finsupp.single none (k - a.degree)) (F.coeff a)
/-- 规定所列各项多项式取值条件。 -/ def MvPolyTotalDegreeCond_30 : Prop := ∀ (ι : Type) (k : ℕ),
  (∀ F : MvPolynomial ι ℤ, F.totalDegree ≤ k → (hom k F).totalDegree ≤ k ∧ (∀ a, (hom k F).coeff a = 0 ∨ ∃ b, (hom k F).coeff a = F.coeff b) ∧
    ∀ (S : Type) [CommRing S] (x : Option ι → S) (t : ι → S), (∀ l, x (some l) = x none * t l) →
      aeval x (hom k F) = x none ^ k * aeval t F) ∧
  ∀ (H : MvPolynomial (Option ι) ℤ) (x : Option ι → ℤ) (t : ι → ℚ) (m : ℕ) (J : ℝ), 0 ≤ J → H ≠ 0 → H.IsHomogeneous k → CharZeroH k m J H →
    x none ≠ 0 → (∀ l, (x (some l) : ℚ) = x none * t l) → eval x H = 0 → ValSMon k m J t
/-- 规定 CharZeroH 的适用条件。 -/ def MvPolyInjectiveCond : Prop := ∀ (ι ι' : Type) (e : ι → ι') (k k' Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (a a' : ι' →₀ ℕ),
  Function.Injective e → 3 * Q ≤ J → CharZeroH k (3 * Q) J F → k + a.degree ≤ k' → k + a'.degree ≤ k' →
  CharZeroH k' Q J (rename e F * monomial a 1) ∧ CharZeroH k' Q J (rename e F * (monomial a 1 - monomial a' 1))
/-- 要求存在 N 等，使所列约束同时成立。 -/ def HeightLogHeightCond_2 : Prop := ∀ (ι : Type) [Fintype ι] (t : ι → ℚ) (B : ℝ), (∀ l, Height.logHeight₁ (t l) ≤ B) → 0 ≤ B →
  ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ intHt N ≤ Fintype.card ι * B ∧ (∀ l, intHt (x l) ≤ Fintype.card ι * B) ∧
    ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N
/-- 要求存在 u 等，使所列约束同时成立。 -/ def ClsPrimesCondition : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 → (∀ f, a f ≠ 0 ∧ d f ≠ 0) →
  (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
  ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧ lam f * B f * d f + mu f * u f = 1 ∧
      intHt (u f) ≤ intHt (a f) ∧ intHt (A f) ≤ intHt (a f) ∧ intHt (B f) ≤ intHt b ∧ intHt (lam f) ≤ intHt (a f) ∧ intHt (mu f) ≤ intHt b + intHt (d f) + 1) ∧
    Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤ ∑ f, intHt (u f)
/-- 给出有限支撑和的等价表达式。 -/ def ClsPrimesCond_3 : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (x : φ → ℚ) (y : ℚ), (∀ f, x f ≠ 0) → y ≠ 0 →
  ∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
    (∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)) + Real.log |(y : ℝ)|
/-- 由 Option 构造 LeadInlCarrier。 -/ abbrev LeadInlCarrier (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3
/-- 取值为 Option φ × ζ ⊕ φ × Fin 2。 -/ abbrev MvPInlCarrier (ζ φ : Type) : Type := Option φ × ζ ⊕ φ × Fin 2
section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
/-- 用有限积定义 optionLeftEqZero。 -/ def optionLeftEqZero (σ ν : Type) (T : Finset φ) : MvPolynomial (LeadInlCarrier σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))
/-- 取值为 X (.inl (some (.inr (bi f))))。 -/ def subgroupEquivEval (σ : Type) (f : Option φ) : MvPolynomial (LeadInlCarrier σ ν φ) ℤ := X (.inl (some (.inr (bi f))))
/-- 用积定义 mvPolyAux_238。 -/ def mvPolyAux_238 : MvPolynomial (LeadInlCarrier σ ν φ) ℤ := rename .inl (hom k D) * (subgroupEquivEval bi σ none * optionLeftEqZero σ ν Finset.univ)
/-- 按构造子分别给出 mvPolyAux_189 的值。 -/ def mvPolyAux_189 : MvPInlCarrier ζ φ → MvPolynomial (LeadInlCarrier σ ν φ) ℤ
  | .inl (f, w) => rename .inl (hom k (b f w)) * (X (.inr (.inl f)) * subgroupEquivEval bi σ none * optionLeftEqZero σ ν Finset.univ)
  | .inr (f, i) => rename .inl (hom k D) * (optionLeftEqZero σ ν (Finset.univ.erase f) *
      if i = 0 then X (.inr (.inr (f, 1))) * subgroupEquivEval bi σ (some f) * X (.inr (.inl none)) ^ a
      else subgroupEquivEval bi σ none * (1 - X (.inr (.inr (f, 2))) * X (.inr (.inr (f, 1))) * X (.inr (.inl (some f))) ^ a))
end
/-- 要求存在满足所列约束的 k'。 -/ def PrimeMvPolyCond_39 : Prop := BallEtaleSizedIteratesData → MvPolyTotalDegreeCond_30 → ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ]
  (n k : ℕ), 0 < n → 0 < k → ∃ k', ∀ (p : ℕ) [Fact p.Prime] (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) (Q₀ : MatCoeffCarrier (ResGeo.PFC p) n σ)
    (R : Option φ → MatCoeffCarrier (ResGeo.PFC p) n ζ), D.totalDegree ≤ k → (∀ f w, (b f w).totalDegree ≤ k) → Q₀ ≠ 0 →
    Q₀ ∈ smDep p _ _ 1 k → (∀ f, R f ∈ smDep p _ _ 1 k ∧ SubfieldIsUnitCond p n D (b f) (bi f) Q₀ (R f)) →
    ∃ P, DegSubmodDepLocDenData p (ResGeo.PFC p) n (up p (mvPolyAux_238 k D bi)) (fun l => up p (mvPolyAux_189 k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) k' P ∧
      ∀ (τ : LeadInlCarrier σ ν φ ⊕ MvPInlCarrier ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ smDep p _ _ τ (t₀ * (n * k : ℕ))
/-- 要求存在满足所列约束的 P。 -/ def PrimeMvPolyCond_70 (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] (n k k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) (Q₀ : MatCoeffCarrier (ResGeo.PFC p) n σ)
    (R : Option φ → MatCoeffCarrier (ResGeo.PFC p) n ζ), D.totalDegree ≤ k → (∀ f w, (b f w).totalDegree ≤ k) → Q₀ ≠ 0 →
    Q₀ ∈ smDep p _ _ 1 k → (∀ f, R f ∈ smDep p _ _ 1 k ∧ SubfieldIsUnitCond p n D (b f) (bi f) Q₀ (R f)) →
    ∃ P, DegSubmodDepLocDenData p (ResGeo.PFC p) n (up p (mvPolyAux_238 k D bi)) (fun l => up p (mvPolyAux_189 k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) k' P ∧
      ∀ (τ : LeadInlCarrier σ ν φ ⊕ MvPInlCarrier ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ smDep p _ _ τ (t₀ * (n * k : ℕ))
/-- 用基数定义 arithmeticSubmodMatrix_22。 -/ def arithmeticSubmodMatrix_22 (n k k' hCardEqBy_13 hCardEqBy_16 commuteAux_59 twoAux_2 : ℕ) : ℕ :=
  8 * (n * k + 2) * (commuteAux_59 + 1) * (hCardEqBy_13 + hCardEqBy_16 + 2) ^ 2 * (k + 1) ^ 3 + k' + 2 * k + 2 * twoAux_2 + n * k + 3
/-- 规定 MvPolyClsCond 的适用条件。 -/ def ArithSubmodMatrixCond_18 : Prop := MvPolyTotalDegreeCond_30 → MvPolyInjectiveCond → HeightLogHeightCond_2 → ClsPrimesCondition → ClsPrimesCond_3 → MvPolyTotalDegreeCond_23 →
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] (n k k' realAux_132 κ m clsAux_15 hMulEqOne_4 : ℕ),
    0 < n → 0 < k → PrimeMvPolyCond_70 σ ν ζ φ n k k' →
    DenMvPolyCond_8 (LeadInlCarrier σ ν φ) (MvPInlCarrier ζ φ) (Option σ) φ n realAux_132 κ m clsAux_15 hMulEqOne_4 →
    arithmeticSubmodMatrix_22 n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ) (Fintype.card φ) ≤ realAux_132 →
    MvPolyClsCond σ ν ζ φ n k κ m (clsAux_15 + realAux_132 * (Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ + 2) + 3 * hMulEqOne_4 + 1)
      (3 * hMulEqOne_4 + 2 * n * k ^ 2 + 1)
/-- 规定条件 SubmodSubmodCond_5。 -/ def ArithSubmodMatrixCond_22 : Prop := ArithSubmodMatrixCond_18 → MvPolyTotalDegreeCond_30 → MvPolyInjectiveCond → HeightLogHeightCond_2 → ClsPrimesCondition → ClsPrimesCond_3 → MvPolyTotalDegreeCond_23 → PrimeMvPolyCond_39 → SubmodSubmodCond_5
end Arithmetic.submoduleMatrix.IntegerPointTransfer
end
end

/- P.M85885 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.submoduleMatrix.Core
/-- 要求存在满足所列约束的 F。 -/ def DerivationCoordCond : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∃ F : β → MvPolynomial (α ⊕ β) (WittVector p K),
    (∀ l, (F l).totalDegree ≤ c + 1) ∧ ∀ l, rel p K n den num l = mvPolyWittVector p K (aevalId p (fun _ : α ⊕ β => n) K) (F l)
/-- 规定所列各项矩阵条件。 -/ def PrimeCharPCond_87 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (T : MatCoeffCarrier K n (α ⊕ β) →ₗ[K] MatCoeffCarrier K n (α ⊕ β))
  (k θ a : ℕ) (P : MatCoeffCarrier K n (α ⊕ β)), PullInlDenDepData p K n den num T k θ → P ∈ smDep p _ K 1 k →
  (∀ k' : ℕ, arithmeticSubmodMatrix_13 n k θ a ≤ k' → submodAux_193 p K n T θ a P ≤ smDep p _ K 1 k') ∧
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ → P ∈ smDep p _ K τ γ →
    submodAux_193 p K n T θ a P ≤ smDep p _ K τ (a * γ + t₀ * ((2 * k + n * k + 1) * θ : ℕ))
/-- 要求存在满足所列归属条件的 B。 -/ def PrimeCharPCond_91 : Prop := ∀ n k θ a : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
  (T : MatCoeffCarrier K n (α ⊕ β) →ₗ[K] MatCoeffCarrier K n (α ⊕ β)) (P R : MatCoeffCarrier K n (α ⊕ β)) (u₀ : α),
  DerivationCoordCond → BallEtaleSizedIteratesData → Arithmetic.submoduleMatrix.IntegerPointTransfer.PrimeCharPCond_35 → 0 < n → 0 < θ → den.totalDegree ≤ k →
  (∀ l, (num l).totalDegree ≤ k) → aevalEqInl p K n (β := β) den ≠ 0 → PullInlDenDepData p K n den num T k θ →
  P ∈ smDep p _ K 1 k → R ∈ smDep p _ K 1 k → EvalCond p K n den num (P - aevalEqInl_2 p K n (β := β) u₀ * R) →
  ∀ E k' : ℕ, arithmeticSubmodMatrix_14 n k θ a ≤ E → arithmeticSubmodMatrix_6 n k θ a + k * E ≤ k' →
  ∀ X ∈ submodAux_193 p K n T θ a P, ∃ B ∈ smDep p _ K 1 k', aevalEqInl_2 p K n (β := β) u₀ ^ a * B ∈ smDep p _ K 1 k' ∧
    aevalEqInl p K n (β := β) den ^ E * (X - aevalEqInl_2 p K n (β := β) u₀ ^ a * B) ∈
      sm15 p K n k' (rel p K n den num) * smDep p _ K 1 k'
/-- 规定给定元素属于指定的滤过层。 -/ def PrimeCharPCond_107 : Prop := ∀ n k θ a : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (σ : Type) [Fintype σ]
  (e : σ → α) (T : MatCoeffCarrier K n (α ⊕ β) →ₗ[K] MatCoeffCarrier K n (α ⊕ β)) (P : MatCoeffCarrier K n (α ⊕ β)) (Q : MatCoeffCarrier K n σ) (γ : ℝ)
  (A : MatCoeffCarrier K n α) (j : ℕ), DerivationCoordCond → BallEtaleSizedIteratesData → Arithmetic.submoduleMatrix.IntegerPointTransfer.PrimeCharPCond_35 → 0 < n → 0 < θ → Function.Injective e →
  den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) → aevalEqInl p K n (β := β) den ≠ 0 →
  PullInlDenDepData p K n den num T k θ → P ∈ smDep p _ K 1 k → j ≤ k → Q ∈ smDep2 p _ K 1 γ → γ ≤ k → A ∈ smDep p _ K 1 k →
  EvalCond p K n den num (aevalEqInl p K n den ^ j * pull p K n (fun s => .inl (e s)) Q - pull p K n .inl A * P) →
  ∀ E k₁ k₂ : ℕ, arithmeticSubmodMatrix_17 n k θ a ≤ E → arithmeticSubmodMatrix_16 n k θ a + k * E ≤ k₁ → k₁ ≤ k₂ →
  ∀ I : ProjH fun _ : σ => n, idlEqP p 1 I ≤ (θ : ℝ) - 1 →
    aevalEqInl p K n (β := β) den ^ E * pull p K n (fun s => .inl (e s)) (D p K I (Q ^ (a + θ))) ∈
      (submodAux_193 p K n T θ a P ⊔ sm15 p K n k₂ (rel p K n den num)) * smDep p _ K 1 k₁
/-- 要求存在 h 使 h ≠ 0。 -/ def PrimeCharPCond_100 : Prop := ∀ s n k θ a κ : ℕ, PrimeCharPCond_46 (s * (n - 1)) ((a + θ) * k) κ → ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (σ : Type) [Fintype σ] [Nonempty σ]
  (e : σ → α) (M : Submodule K (MatCoeffCarrier K n (α ⊕ β))) (E k₁ k₂ : ℕ) (Q : MatCoeffCarrier K n σ) (γ : ℝ),
  0 < n → Fintype.card σ ≤ s → 2 * s * (n - 1) + 1 ≤ θ → Function.Injective e → InjectiveSubmodDepCond p K n →
  Q ≠ 0 → Q ∈ smDep2 p _ K 1 γ → γ ≤ k → k₁ + κ ≤ k₂ →
  (∀ I : ProjH fun _ : σ => n, idlEqP p 1 I ≤ (θ : ℝ) - 1 →
    aevalEqInl p K n (β := β) den ^ E * pull p K n (fun s => .inl (e s)) (D p K I (Q ^ (a + θ))) ∈ M * smDep p _ K 1 k₁) →
  ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    aevalEqInl p K n (β := β) den ^ E * grpOver p _ K (rename (fun s => Sum.inl (e s)) h) ∈ M * smDep p _ K 1 k₂
end Arithmetic.submoduleMatrix.ConstSaturation
end
end

/- P.M36031 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}
/-- 用系数定义 submodAux_57。 -/ def submodAux_57 {ι κ : Type} (w : ℝ) (r : Pt p κ (MatCoeffCarrier K n ι)) : Submodule K (MatCoeffCarrier K n ι) :=
  (smDep2 p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
/-- 用维特向量定义 wittVector_30。 -/ def wittVector_30 : WittVector p (MatCoeffCarrier K n (α ⊕ β)) := mvPolyWittVector p K (fun a => aevalId p _ K (.inl a)) den
/-- 用维特向量定义 mvPolyAux_89。 -/ def mvPolyAux_89 : Pt p (α ⊕ β) (MatCoeffCarrier K n (α ⊕ β)) :=
  Sum.elim 0 fun l => rel p K n den num l * -wittVector_15 n (wittVector_30 p K n den)
/-- 用有限和定义 posBd。 -/ def posBd [Finite α] [Finite β] (t : ℕ) : MatCoeffCarrier K n (α ⊕ β) →ₗ[K] MatCoeffCarrier K n (α ⊕ β) :=
  ∑ I ∈ depAux_20 p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((wittVector_30 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - depAux_2 p I)) *
      ev K _ (mvPolyAux_89 p K n den num) (monomial I 1)) ∘ₗ D p K I
end
end Arithmetic.submoduleMatrix.ConstSaturation
end
end

/- P.M56690 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.submoduleMatrix.Core
/-- 规定 rowAux 的适用条件。 -/ def PrimeCharPCond_48 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S),
  rowAux n (D * wittVector_15 n D) (WittVector.teichmuller p (D.coeff 0) ^ n)
/-- 规定所列各项维特向量条件。 -/ def PrimeCharPCond_51 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (ι : Type) (ω : ι → ℝ) (γ : ℝ) (D : WittVector p (MatCoeffCarrier K n ι)),
  (∀ j < n, D.coeff j ∈ smDep p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (wittVector_15 n D).coeff j ∈ smDep p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    (-wittVector_15 n D).coeff j ∈ smDep p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))
/-- 规定所列各项维特向量条件。 -/ def PrimeCharPCond_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ) (τ : α ⊕ β → ℝ) (t₀ : ℝ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ j < n,
    (wittVector_30 p K n (β := β) den).coeff j ∈ smDep p _ K τ (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    ∀ l, (rel p K n den num l).coeff j ∈ smDep p _ K τ (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))
/-- 规定 (r i * Z).coeff j 属于右端集合。 -/ def PrimeCharPCond_77 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (ι κ : Type) (r : Pt p κ (MatCoeffCarrier K n ι)) (i : κ)
  (Z : WittVector p (MatCoeffCarrier K n ι)) (ω : ι → ℝ) (γ : ℝ), (∀ j < n, Z.coeff j ∈ smDep p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (r i * Z).coeff j ∈ submodAux_57 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r * smDep p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))
/-- 规定给定元素属于指定的滤过层。 -/ def PrimeCharPCond_196 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∀ l, ∀ j < n,
    (mvPolyAux_89 p K n den num (.inr l)).coeff j ∈
      submodAux_57 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (rel p K n den num) * smDep p _ K 1 (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))
/-- 规定条件 PrimeCharPCond_196。 -/ def ArithSubmodMatrixCond_20 : Prop := PrimeCharPCond_51 → PrimeCharPCond_16 → PrimeCharPCond_77 → PrimeCharPCond_196
/-- 规定左端为 0。 -/ def PrimeCharPCond_191 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (b : ℕ) (A : MatCoeffCarrier K n (α ⊕ β)),
  0 < n → aevalEqInl p K n (β := β) den ≠ 0 → A ∈ smDep p _ K 1 b → EvalCond p K n den num A →
  ∑ I ∈ depAux_30 p (fun _ : α ⊕ β => n) b, D p K I A * ((wittVector_30 p K n (β := β) den).coeff 0 ^
    (n * (p ^ (n - 1) * b - depAux_2 p I)) * ev K _ (mvPolyAux_89 p K n den num) (monomial I 1)) = 0
/-- 规定条件 PrimeCharPCond_191。 -/ def ArithSubmodMatrixCond_10 : Prop := PrimeCharPCond_48 → PrimeCharPCond_191
/-- 给出 posBd 的计算公式。 -/ def PrimeCharPCond_79 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (N : MatCoeffCarrier K n α) (A : MatCoeffCarrier K n (α ⊕ β)),
  posBd p K n den num t (pull p K n .inl N * A) = pull p K n .inl N * posBd p K n den num t A
/-- 给出 posBd p K n den num t 1 的等价表达式。 -/ def PrimeCharPCond_84 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ), 0 < n → 0 < t →
  posBd p K n den num t 1 = aevalEqInl p K n (β := β) den ^ (n * t)
/-- 规定 posBd p K n den num t A 属于右端集合。 -/ def PrimeCharPCond_129 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ), 0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) (A : MatCoeffCarrier K n (α ⊕ β)), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ smDep p _ K τ γ →
    posBd p K n den num t A ∈ smDep p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))
/-- 规定条件 PrimeCharPCond_129。 -/ def ArithSubmodMatrixCond_6 : Prop := PrimeCharPCond_51 → PrimeCharPCond_16 → PrimeCharPCond_129
/-- 规定给定元素属于指定的滤过层。 -/ def PrimeCharPCond_166 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ), 0 < n → 0 < t → den.totalDegree ≤ c →
  (∀ l, (num l).totalDegree ≤ c) → aevalEqInl p K n (β := β) den ≠ 0 →
  ∀ (b : ℕ) (A : MatCoeffCarrier K n (α ⊕ β)), t ≤ b → A ∈ smDep p _ K 1 b → EvalCond p K n den num A →
    aevalEqInl p K n (β := β) den ^ (n * (b - t)) * posBd p K n den num t A ∈
      maxIdealId p K n t b (rel p K n den num) * smDep p _ K 1 (b + n * c * b : ℕ)
/-- 规定条件 PrimeCharPCond_166。 -/ def ArithSubmodMatrixCond_13 : Prop := PrimeCharPCond_191 → PrimeCharPCond_196 → PrimeCharPCond_16 → PrimeCharPCond_166
end Arithmetic.submoduleMatrix.ConstSaturation
end
end

/- P.M03307 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux Arithmetic.submoduleMatrix.Core
/-- 证明条件 CharZeroIsAlgClosedCond_16。 -/ theorem primeCharP_10 (hE : PrimeCharPCond_48) (hD : PrimeCharPCond_51) (hR : PrimeCharPCond_16) (hW : PrimeCharPCond_77)
    (hC : ArithSubmodMatrixCond_20) (hT : ArithSubmodMatrixCond_10) (hP : PrimeCharPCond_79) (h1 : PrimeCharPCond_84)
    (hRD : ArithSubmodMatrixCond_6) (hRT : ArithSubmodMatrixCond_13) :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), CharZeroIsAlgClosedCond_16 p K n den num := by
  intro p _ K _ _ n α β _ _ den num c t hn ht hden hnum hEq34
  exact ⟨posBd p K n den num t, fun N A => hP p K n α β den num t N A, h1 p K n α β den num t hn ht,
    fun τ t₀ γ A h0 hτ hA => hRD hD hR p K n α β den num c t hn hden hnum τ t₀ γ A h0 hτ hA,
    fun b A hb hA hV => hRT (hT hE) (hC hD hR hW) hR p K n α β den num c t hn ht hden hnum hEq34 b A hb hA hV⟩
/-- 证明条件 BallEtaleSizedIteratesData。 -/ theorem denNum
    (hR : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), CharZeroIsAlgClosedCond_16 p K n den num)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), MvPolyWittVectorCond p K n) (hB : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), MvPolyWittVectorCond_2 p K n) (hP : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), InjectiveSubmodDepCond p K n)
    (hC : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), AvoidsCenters p K n) : BallEtaleSizedIteratesData :=
  fun p _ K _ _ n => ⟨fun α β _ _ den num => hR p K n α β den num, hT p K n, hB p K n, hP p K n, hC p K n⟩
/-- 选取满足所列约束的 𝒳。 -/ theorem denNum_14 (hRE : DerivationCoordCond) (num5 : PrimeCharPCond_87) (hSLImpl : PrimeCharPCond_91)
    (hSC : PrimeCharPCond_107) (numAux_6 : PrimeCharPCond_100) (arithmeticSubmodMatrix_87 : Arithmetic.submoduleMatrix.IntegerPointTransfer.PrimeCharPCond_35) (hT : BallEtaleSizedIteratesData)
    (s n k a κ : ℕ) (hn : 0 < n) (hκ : PrimeCharPCond_46 (s * (n - 1)) ((a + arithmeticSubmodMatrix_29 s n) * k) κ)
    (p : ℕ) [Fact p.Prime] (hp : κ < p) (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type)
    [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α) (P : MatCoeffCarrier K n (α ⊕ β))
    (hs : Fintype.card σ ≤ s) (he : Function.Injective e) (hden : den.totalDegree ≤ k)
    (hnum : ∀ l, (num l).totalDegree ≤ k) (hEq34 : aevalEqInl p K n (β := β) den ≠ 0)
    (hIn : DegSubmodDepLocDenData p K n den num e u k P) :
    ∃ 𝒳, SubmodDegSubmodDepDenData p K n den num e u a ((2 * k + n * k + 1) * arithmeticSubmodMatrix_29 s n) κ (arithmeticSubmodMatrix_14 n k (arithmeticSubmodMatrix_29 s n) a + arithmeticSubmodMatrix_17 n k (arithmeticSubmodMatrix_29 s n) a)
      (arithmeticSubmodMatrix_6 n k (arithmeticSubmodMatrix_29 s n) a + arithmeticSubmodMatrix_16 n k (arithmeticSubmodMatrix_29 s n) a + arithmeticSubmodMatrix_13 n k (arithmeticSubmodMatrix_29 s n) a + k * (arithmeticSubmodMatrix_14 n k (arithmeticSubmodMatrix_29 s n) a + arithmeticSubmodMatrix_17 n k (arithmeticSubmodMatrix_29 s n) a) + κ) P 𝒳 := by
  have hθ : 0 < arithmeticSubmodMatrix_29 s n := Nat.succ_pos _
  obtain ⟨T, hPowEqPoly, cofNorm, argumentAux, tendstoFilter_6⟩ := (hT p K n).1 α β den num k (arithmeticSubmodMatrix_29 s n) hn hθ hden hnum hEq34
  have hspec : PullInlDenDepData p K n den num T k (arithmeticSubmodMatrix_29 s n) := ⟨hPowEqPoly, cofNorm, argumentAux, tendstoFilter_6⟩
  obtain ⟨hdegAux, hUnfoldE⟩ := num5 p K n α β den num T k (arithmeticSubmodMatrix_29 s n) a P hspec hIn.deg
  obtain ⟨Q, γ, A, j, hj, hAevalGtElim, hQ, hγ, hA, hV⟩ := hIn.top
  refine ⟨submodAux_193 p K n T (arithmeticSubmodMatrix_29 s n) a P, ⟨hdegAux _ (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans
      (Nat.le_add_right _ _)), fun τ t₀ γ' h0 hτ hγ' hP => hUnfoldE τ t₀ γ' h0 hτ hγ' hP, ?_, ?_⟩⟩
  · intro f X hX
    obtain ⟨R, hR, hDetEq⟩ := hIn.loc f
    exact hSLImpl n k (arithmeticSubmodMatrix_29 s n) a p K α β den num T P R (u f) hRE hT arithmeticSubmodMatrix_87 hn hθ hden hnum hEq34 hspec hIn.deg hR hDetEq _ _
      (Nat.le_add_right _ _) ((Nat.add_le_add_right ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _).trans
        (Nat.le_add_right _ _)) X hX
  · exact numAux_6 s n k (arithmeticSubmodMatrix_29 s n) a κ hκ p hp K α β den num σ e _ _ _ _ Q γ hn hs le_rfl he (hT p K n).2.2.2.1 hAevalGtElim hQ hγ
      le_rfl fun I hI => hSC n k (arithmeticSubmodMatrix_29 s n) a p K α β den num σ e T P Q γ A j hRE hT arithmeticSubmodMatrix_87 hn hθ he hden hnum hEq34 hspec
        hIn.deg hj hQ hγ hA hV _ _ _ (Nat.le_add_left _ _)
        (Nat.add_le_add_right ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) _) (Nat.le_add_right _ _) I hI
/-- 证明条件 CardCondSubmodSubmod。 -/ theorem denNum_16 (hRE : DerivationCoordCond) (num5 : PrimeCharPCond_87) (hSLImpl : PrimeCharPCond_91)
    (hSC : PrimeCharPCond_107) (numAux_6 : PrimeCharPCond_100) (arithmeticSubmodMatrix_87 : Arithmetic.submoduleMatrix.IntegerPointTransfer.PrimeCharPCond_35) : CardCondSubmodSubmod := by
  intro hT s n k hn
  refine ⟨(2 * k + n * k + 1) * arithmeticSubmodMatrix_29 s n, fun a => ?_⟩
  obtain ⟨κ, hκ⟩ := mvPolyNeIsHomog_2 (s * (n - 1)) ((a + arithmeticSubmodMatrix_29 s n) * k)
  exact ⟨κ, _, _, fun p _ hp K _ _ _ α β σ φ _ _ _ _ den num e u P hs he hden hnum hEq34 hIn =>
    denNum_14 hRE num5 hSLImpl hSC numAux_6 arithmeticSubmodMatrix_87 hT s n k a κ hn hκ p hp K α β σ φ den num e u P hs he hden hnum hEq34 hIn⟩
end Arithmetic.submoduleMatrix.ConstSaturation
end
end

/- P.M01429 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β : Type}
omit [Fact p.Prime] in
/-- 给出 idlEqP p 1 I 的等价表达式。 -/ theorem powEq_39 {ι : Type} (I : ProjH fun _ : ι => n) :
    idlEqP p 1 I = depAux_2 p I * (p : ℝ) / (p : ℝ) ^ n := by
  simp only [idlEqP, depAux_2, Finsupp.weight_apply, Finsupp.sum, natBd, Pi.one_apply, one_mul, Nat.cast_sum,
    Finset.sum_mul, Finset.sum_div, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  exact Finset.sum_congr rfl fun v _ => by rw [pow_succ]; ring
/-- 化简左端为 0。 -/ theorem denEqZero (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {I : ProjH fun _ : α ⊕ β => n} {v : inrE fun _ : α ⊕ β => n}
    (hvAux : v ∈ I.support) {a : α} (ha : v.1.1 = Sum.inl a) :
    ev K _ (mvPolyAux_89 p K n den num) (monomial I 1) = 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_eq_zero hvAux ?_
  rw [ha]
  simp [mvPolyAux_89, Finsupp.mem_support_iff.1 hvAux]
omit [Fact p.Prime] in
/-- 给出 pull 的计算公式。 -/ theorem renameEq_18 (N : MatCoeffCarrier K n α) :
    pull p K n (Sum.inl : α → α ⊕ β) N =
      rename (fun v : inrE fun _ : α => n => (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : inrE fun _ : α ⊕ β => n)) N := by
  refine congrArg (fun f : MatCoeffCarrier K n α →ₐ[K] MatCoeffCarrier K n (α ⊕ β) => f N) (MvPolynomial.algHom_ext fun v => ?_)
  rw [pull, depEqCoeff]
  erw [rename_X]
  simp [aevalId, v.2]
  rfl
/-- 证明 D p K J (pull p K n Sum.inl N) = 0。 -/ theorem pullEqZero [Fintype α] [Fintype β] (N : MatCoeffCarrier K n α) {J : ProjH fun _ : α ⊕ β => n} {v : inrE fun _ : α ⊕ β => n}
    (hvAux : v ∈ J.support) {l : β} (hl : v.1.1 = Sum.inr l) :
    D p K J (pull p K n Sum.inl N) = 0 := by
  classical
  let ω : α ⊕ β → ℝ := Sum.elim (fun _ => 0) fun _ => 1
  have hω : ∀ x, 0 ≤ ω x := by intro x; cases x <;> simp [ω]
  have h0 : pull p K n Sum.inl N ∈ smDep p _ K ω 0 := by
    rw [renameEq_18]
    refine depIffSupp.2 fun b hb => ?_
    have transcendentalAlgebraMap_9 : ∀ u ∈ b.support, ω u.1.1 = 0 := by
      intro u hu
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ ((mem_vars_iff_mem_support u).2 ⟨b, hb, hu⟩))
      simp [ω]
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum]
    exact (Finset.sum_eq_zero fun u hu => by rw [transcendentalAlgebraMap_9 u hu, zero_mul, smul_zero]).le
  have h1 := depMem J h0
  have hpos : 0 < idlEqP p ω J := by
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun u _ => smul_nonneg (Nat.zero_le _) (mul_nonneg (hω _) (valPos16 u).le))
      ⟨v, hvAux, ?_⟩
    rw [hl]
    exact smul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hvAux)) (by simpa [ω] using valPos16 v)
  rw [← MvPolynomial.support_eq_empty]
  by_contra hNeA
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hNeA
  have := (depIffSupp.1 h1) a ha
  have := degNonneg (p := p) hω a
  linarith
/-- 证明 D p K I 1 = 0。 -/ theorem valueEqZero_619 {ι : Type} {dep : ι → ℕ} {I : ProjH dep} (hI : I ≠ 0) : D p K I 1 = 0 := by
  classical
  rw [pderiv2, map_one, coeff_one]
  exact ite_eq_right_iff.2 fun h => absurd h (Ne.symm hI)
/-- 给出 posBd p K n den num t A 的等价表达式。 -/ theorem denEq_4 [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (A : MatCoeffCarrier K n (α ⊕ β)) :
    posBd p K n den num t A = ∑ I ∈ depAux_20 p (fun _ : α ⊕ β => n) t, D p K I A *
      ((wittVector_30 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - depAux_2 p I)) *
        ev K _ (mvPolyAux_89 p K n den num) (monomial I 1)) := by
  simp [posBd, LinearMap.sum_apply, mul_assoc]
/-- 证明两组条件等价。 -/ theorem iffMemFilterMemToFinset {ι : Type} [Finite ι] {t : ℝ} {I : ProjH fun _ : ι => n} :
    I ∈ depAux_20 p (fun _ : ι => n) t ↔ idlEqP p 1 I < t := by
  simp only [depAux_20, depAux_30, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
end
/-- 证明条件 PrimeCharPCond_79。 -/ theorem denNum_6 : PrimeCharPCond_79 := by
  intro p _ K _ _ n α β _ _ den num t N A
  classical
  rw [denEq_4, denEq_4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : ∃ v ∈ I.support, ∃ a, v.1.1 = Sum.inl a
  · obtain ⟨v, hvAux, a, ha⟩ := hI
    rw [denEqZero den num hvAux ha]
    simp
  simp only [not_exists, not_and] at hI
  have hD : D p K I (pull p K n Sum.inl N * A) = pull p K n Sum.inl N * D p K I A := by
    rw [mulEqHasAntidiagonal, Finset.sum_eq_single (0, I)]
    · rw [depEqOne]
      rfl
    · intro q hq hNeA
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have hq1Aux : q.1 ≠ 0 := by
        intro h
        apply hNeA
        ext1
        · exact h
        · simpa [h] using hq
      obtain ⟨v, hvAux⟩ := Finsupp.support_nonempty_iff.2 hq1Aux
      have hSupportEqBy_2 : v ∈ I.support := by
        rw [Finsupp.mem_support_iff] at hvAux ⊢
        rw [← hq, Finsupp.add_apply]
        omega
      rcases h : v.1.1 with a | l
      · exact absurd h (hI v hSupportEqBy_2 a)
      · rw [pullEqZero N hvAux h, zero_mul]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)) h
  rw [hD]
  ring
/-- 证明条件 PrimeCharPCond_84。 -/ theorem denNum_3 : PrimeCharPCond_84 := by
  intro p _ K _ _ n α β _ _ den num t hn ht
  rw [denEq_4, Finset.sum_eq_single 0]
  · rw [depEqOne]
    simp only [Module.End.one_apply, depAux_2, map_zero, Nat.sub_zero, ← one_def, map_one, mul_one,
      one_mul, aevalEqInl, wittVector_30]
    rw [← pow_mul]
    congr 1
    ring
  · intro I _ hI
    rw [valueEqZero_619 hI, zero_mul]
  · intro h
    exact absurd (iffMemFilterMemToFinset.2 (by simp [idlEqP]; exact_mod_cast ht)) h
section degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
/-- 证明 Q ∈ smDep p _ K ω γ'。 -/ theorem qMemDep_9 {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} {Q : MatCoeffCarrier K n ι} (h : Q ∈ smDep p _ K ω γ)
    (hγ : γ ≤ γ') : Q ∈ smDep p _ K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hγ
/-- 证明左端属于 smDep p _ K ω γ。 -/ theorem depMembership_15 {ι : Type} {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : MatCoeffCarrier K n ι) ∈ smDep p _ K ω γ := by
  classical
  refine depIffSupp.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simpa [idlEqP] using hγ
/-- 用系数定义 toAddSubgroupCastZero。 -/ def toAddSubgroupCastZero {ι : Type} (τ : ι → ℝ) (u : ℝ) : WVD.MulSubgroups (MatCoeffCarrier K n ι) where
  F x := (smDep p _ K τ (x * u)).toAddSubgroup
  one := by
    show (1 : MatCoeffCarrier K n ι) ∈ smDep p _ K τ (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul]
    exact depMembership_15 le_rfl
  mul := fun {x y a b} ha hb => by
    show a * b ∈ smDep p _ K τ (((x + y : ℤ) : ℝ) * u)
    rw [Int.cast_add, add_mul]
    exact mulDep ha hb
/-- 证明左端属于 smDep p _ K τ (a * idlEqP p 1 I)。 -/ theorem monomialMemDep_4 {ι κ : Type} {τ : ι → ℝ} (z : Pt p κ (MatCoeffCarrier K n ι)) (a : ℝ)
    (hz : ∀ v : inrE fun _ : κ => n, (z v.1.1).coeff v.1.2 ∈ smDep p _ K τ (a * natBd p v)) (I : ProjH fun _ : κ => n) :
    ev K _ z (monomial I 1) ∈ smDep p _ K τ (a * idlEqP p 1 I) := by
  classical
  have key : ∀ s : Finset (inrE fun _ : κ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      smDep p _ K τ (∑ v ∈ s, (I v : ℝ) * (a * natBd p v)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using depMembership_15 (p := p) (K := K) (n := n) (ω := τ) le_rfl
    | insert v s hvAux ih =>
      rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
      exact mulDep (powDep (hz v) _) ih
  have e : a * idlEqP p 1 I = ∑ v ∈ I.support, (I v : ℝ) * (a * natBd p v) := by
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _
/-- 证明给定元素属于指定的滤过层。 -/ theorem denMemAdd [CharP K p] {α β : Type} (hID : PrimeCharPCond_51) (hRD : PrimeCharPCond_16)
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) {c : ℕ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ : ℝ}
    (h0 : 0 ≤ t₀) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (v : inrE fun _ : α ⊕ β => n) :
    (mvPolyAux_89 p K n den num v.1.1).coeff v.1.2 ∈ smDep p _ K τ (t₀ * (n * c + 1) * natBd p v) := by
  have hvAux : v.1.2 < n := v.2
  rcases h : v.1.1 with a | l
  · simp [mvPolyAux_89]
  have hR := hRD p K n α β den num c τ t₀ hden hnum h0 hτ
  let u : ℝ := t₀ * p / (p : ℝ) ^ n
  have hrel : WVD.AnalyticAtH (toAddSubgroupCastZero (p := p) (K := K) (n := n) τ u) ((c : ℤ) + 1) (n - 1) (rel p K n den num l) := by
    intro j hj
    have hb := (hR j (by omega)).2 l
    show _ ∈ smDep p _ K τ (((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) = ((((c : ℤ) + 1) * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hinv : WVD.AnalyticAtH (toAddSubgroupCastZero (p := p) (K := K) (n := n) τ u) (((n : ℤ) - 1) * c) (n - 1)
      (-wittVector_15 n (wittVector_30 p K n (β := β) den)) := by
    intro j hj
    have hb := (hID p K n (α ⊕ β) τ (t₀ * c) (wittVector_30 p K n den) (fun j hj => (hR j hj).1) j (by omega)).2
    show _ ∈ smDep p _ K τ (((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u)
    have e : ((n : ℝ) - 1) * (t₀ * c) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
        ((((n : ℤ) - 1) * c * (p : ℤ) ^ j : ℤ) : ℝ) * u := by
      simp only [u]
      push_cast
      ring
    rwa [e] at hb
  have hb := WVD.AnalyticAtH.mul hrel hinv v.1.2 (by omega)
  have e : (((((c : ℤ) + 1) + ((n : ℤ) - 1) * c) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * u = t₀ * (n * c + 1) * natBd p v := by
    simp only [u, natBd]
    push_cast
    ring
  change (rel p K n den num l * -wittVector_15 n (wittVector_30 p K n den)).coeff v.1.2 ∈ _
  exact e ▸ hb
end degree
/-- 证明条件 ArithSubmodMatrixCond_6。 -/ theorem denNum_4 : ArithSubmodMatrixCond_6 := by
  intro hID hRD p _ K _ _ n α β _ _ den num c t hn hden hnum τ t₀ γ A h0 hτ hA
  classical
  rw [denEq_4]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hd := iffMemFilterMemToFinset.1 hI
  have hR := hRD p K n α β den num c τ t₀ hden hnum h0 hτ
  set L := depAux_2 p I with hL
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have hq0Aux : 0 < q := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have realAux_31 : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
  have hLamEq_4 : (L : ℝ) * q = idlEqP p 1 I := by
    rw [powEq_39, hq, mul_div_assoc]
  have hBlockTriangularEqBy : L ≤ p ^ (n - 1) * t := by
    have h1 : (L : ℝ) * q < ((p ^ (n - 1) * t : ℕ) : ℝ) * q := by
      rw [hLamEq_4, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, realAux_31, mul_one]
      exact hd
    exact_mod_cast (lt_of_mul_lt_mul_right h1 hq0Aux.le).le
  have hden0Impl := powDep (hR 0 hn).1 (n * (p ^ (n - 1) * t - L))
  have hDenEq_5 := monomialMemDep_4 (mvPolyAux_89 p K n den num) (t₀ * (n * c + 1))
    (denMemAdd hID hRD den num hden hnum h0 hτ) I
  refine qMemDep_9 (mulDep (depMem I hA) (mulDep hden0Impl hDenEq_5)) ?_
  have he : ((n * (p ^ (n - 1) * t - L) : ℕ) : ℝ) * (t₀ * c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * t₀ * c * (t - idlEqP p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub hBlockTriangularEqBy, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * t₀ * c * t) * realAux_31 - (n * t₀ * c) * hLamEq_4
  rw [he]
  have h1 : t₀ * idlEqP p 1 I ≤ t₀ * t := mul_le_mul_of_nonneg_left hd.le h0
  have h2 : 0 ≤ t₀ * c * t := by positivity
  have h3 := degNonneg (p := p) (fun l => (hτ l).1) I
  push_cast
  nlinarith
section maxIdealId
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
/-- 证明左端属于 smDep2 p _ K ω 0。 -/ theorem depMembership_22 {ι : Type} {ω : ι → ℝ} : (1 : MatCoeffCarrier K n ι) ∈ smDep2 p _ K ω 0 := by
  classical
  refine depIffSupp2.2 fun a ha => ?_
  rw [MvPolynomial.mem_support_iff, coeff_one] at ha
  have h0 : a = 0 := by
    by_contra h
    exact ha (ite_eq_right_iff.2 fun h' => absurd h' (Ne.symm h))
  subst h0
  simp [idlEqP]
/-- 以 smDep p _ K ω (a + a') 作为左端的上界。 -/ theorem depBound_7 {ι : Type} {ω : ι → ℝ} (a a' : ℝ) :
    smDep p (fun _ : ι => n) K ω a * smDep p _ K ω a' ≤ smDep p _ K ω (a + a') :=
  Submodule.mul_le.2 fun _ hx _ hy => mulDep hx hy
/-- 以 submodAux_57 p K n (w + w') r 作为左端的上界。 -/ theorem mulLeAdd_10 {ι κ : Type} (r : Pt p κ (MatCoeffCarrier K n ι)) (w w' : ℝ) :
    submodAux_57 p K n w r * submodAux_57 p K n w' r ≤ submodAux_57 p K n (w + w') r := by
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨X * Y, mulDep3 hX hY, by simp only [AlgHom.toLinearMap_apply, map_mul]⟩
/-- 证明 x * y 属于右端集合。 -/ theorem mulMemAdd_19 {ι κ : Type} (r : Pt p κ (MatCoeffCarrier K n ι)) (a : ℝ) {w w' : ℝ} {x y : MatCoeffCarrier K n ι}
    (hx : x ∈ submodAux_57 p K n w r * smDep p _ K 1 (a * w)) (hy : y ∈ submodAux_57 p K n w' r * smDep p _ K 1 (a * w')) :
    x * y ∈ submodAux_57 p K n (w + w') r * smDep p _ K 1 (a * (w + w')) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm] at h
  rw [mul_add]
  exact mul_le_mul' (mulLeAdd_10 r w w') (depBound_7 _ _) h
/-- 证明 (1 : MatCoeffCarrier K n ι) 属于右端集合。 -/ theorem mulMembership_40 {ι κ : Type} (r : Pt p κ (MatCoeffCarrier K n ι)) (a : ℝ) :
    (1 : MatCoeffCarrier K n ι) ∈ submodAux_57 p K n 0 r * smDep p _ K 1 (a * 0) := by
  rw [← mul_one (1 : MatCoeffCarrier K n ι), mul_zero]
  exact Submodule.mul_mem_mul (Submodule.mem_map.2 ⟨1, depMembership_22, by simp only [AlgHom.toLinearMap_apply, map_one]⟩) (depMembership_15 le_rfl)
/-- 证明 ev K _ z (monomial I 1) 属于右端集合。 -/ theorem monomialMemMul {ι κ σ : Type} (r : Pt p κ (MatCoeffCarrier K n ι)) (z : Pt p σ (MatCoeffCarrier K n ι)) (a : ℝ)
    (hz : ∀ v : inrE fun _ : σ => n, (z v.1.1).coeff v.1.2 ∈ submodAux_57 p K n (natBd p v) r * smDep p _ K 1 (a * natBd p v))
    (I : ProjH fun _ : σ => n) :
    ev K _ z (monomial I 1) ∈ submodAux_57 p K n (idlEqP p 1 I) r * smDep p _ K 1 (a * idlEqP p 1 I) := by
  classical
  have hpowA : ∀ (v : inrE fun _ : σ => n) (k : ℕ), (z v.1.1).coeff v.1.2 ^ k ∈
      submodAux_57 p K n (k * natBd p v) r * smDep p _ K 1 (a * (k * natBd p v)) := by
    intro v k
    induction k with
    | zero => simpa using mulMembership_40 r a
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact mulMemAdd_19 r a ih (hz v)
  have key : ∀ s : Finset (inrE fun _ : σ => n), (∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v) ∈
      submodAux_57 p K n (∑ v ∈ s, (I v : ℝ) * natBd p v) r * smDep p _ K 1 (a * ∑ v ∈ s, (I v : ℝ) * natBd p v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using mulMembership_40 r a
    | insert v s hvAux ih =>
      rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
      exact mulMemAdd_19 r a (hpowA v (I v)) ih
  have e : idlEqP p 1 I = ∑ v ∈ I.support, (I v : ℝ) * natBd p v := by
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _
/-- 证明 depAux_2 p I ≤ p ^ (n - 1) * x 等条件。 -/ theorem powBoundAux_511 {ι κ : Type} {τ : ι → ℝ} {a : ℝ} {Q : MatCoeffCarrier K n ι} (hn : 0 < n)
    {I : ProjH fun _ : κ => n} {x : ℕ} (hI : idlEqP p 1 I ≤ x)
    (hQ : Q ∈ smDep p _ K τ (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n))) :
    depAux_2 p I ≤ p ^ (n - 1) * x ∧
      Q ^ (n * (p ^ (n - 1) * x - depAux_2 p I)) ∈ smDep p _ K τ (n * a * (x - idlEqP p 1 I)) := by
  set L := depAux_2 p I
  set q : ℝ := (p : ℝ) / (p : ℝ) ^ n with hq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hq0Aux : 0 < q := by positivity
  have realAux_31 : ((p ^ (n - 1) : ℕ) : ℝ) * q = 1 := by
    have : ((p ^ (n - 1) : ℕ) : ℝ) * p = (p : ℝ) ^ n := by
      rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hq, ← mul_div_assoc, this, div_self (pow_ne_zero _ hp0.ne')]
  have hLamEq_4 : (L : ℝ) * q = idlEqP p 1 I := by
    rw [powEq_39, hq, mul_div_assoc]
  have hOneLeLog : L ≤ p ^ (n - 1) * x := by
    have h1 : (L : ℝ) * q ≤ ((p ^ (n - 1) * x : ℕ) : ℝ) * q := by
      rw [hLamEq_4, Nat.cast_mul, mul_comm (((p ^ (n - 1) : ℕ) : ℝ)), mul_assoc, realAux_31, mul_one]
      exact hI
    exact_mod_cast le_of_mul_le_mul_right h1 hq0Aux
  refine ⟨hOneLeLog, ?_⟩
  have he : ((n * (p ^ (n - 1) * x - L) : ℕ) : ℝ) * (a * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) =
      n * a * (x - idlEqP p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub hOneLeLog, Nat.cast_mul, zero_add, pow_one, ← hq]
    linear_combination (n * a * x) * realAux_31 - (n * a) * hLamEq_4
  have h := powDep hQ (n * (p ^ (n - 1) * x - L))
  rwa [he] at h
end maxIdealId
/-- 证明条件 ArithSubmodMatrixCond_13。 -/ theorem denNum_7 : ArithSubmodMatrixCond_13 := by
  intro evalEval14 subfieldInvFun hRD p _ K _ _ n α β _ _ den num c t hn ht hden hnum hEq34 b A htbAux hA hV
  classical
  have htb' : (t : ℝ) ≤ b := by exact_mod_cast htbAux
  have hR1 := hRD p K n α β den num c 1 1 hden hnum zero_le_one fun _ => ⟨zero_le_one, le_rfl⟩
  have hden0Impl := (hR1 0 hn).1
  set f : ProjH (fun _ : α ⊕ β => n) → MatCoeffCarrier K n (α ⊕ β) := fun I => D p K I A *
    ((wittVector_30 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - depAux_2 p I)) *
      ev K _ (mvPolyAux_89 p K n den num) (monomial I 1)) with hf
  have hlowAux : aevalEqInl p K n (β := β) den ^ (n * (b - t)) * posBd p K n den num t A =
      ∑ I ∈ depAux_20 p (fun _ : α ⊕ β => n) t, f I := by
    rw [denEq_4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hL := (powBoundAux_511 hn (iffMemFilterMemToFinset.1 hI).le hden0Impl).1
    have hLbImpl : depAux_2 p I ≤ p ^ (n - 1) * b := hL.trans (Nat.mul_le_mul_left _ htbAux)
    have e : p ^ (n - 1) * (n * (b - t)) + n * (p ^ (n - 1) * t - depAux_2 p I) =
        n * (p ^ (n - 1) * b - depAux_2 p I) := by
      zify [htbAux, hL, hLbImpl]
      ring
    simp only [hf, aevalEqInl, wittVector_30]
    rw [← e, pow_add, pow_mul]
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not (depAux_30 p (fun _ : α ⊕ β => n) b)
    (fun I => idlEqP p 1 I < t) f
  have hRangeEq_5 : (depAux_30 p (fun _ : α ⊕ β => n) b).filter (fun I => idlEqP p 1 I < t) = depAux_20 p _ t := by
    ext I
    simp only [depAux_20, depAux_30, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨h.le, h⟩
    · rintro ⟨-, h⟩
      exact ⟨h.le.trans htb', h⟩
  have hSumEqDen : ∑ I ∈ depAux_30 p (fun _ : α ⊕ β => n) b, f I = 0 := evalEval14 p K n α β den num b A hn hEq34 hA hV
  rw [hRangeEq_5, hSumEqDen] at hsplit
  rw [hlowAux, eq_neg_of_add_eq_zero_left hsplit]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun I hI => ?_)
  rw [Finset.mem_filter] at hI
  have hIntegrableGt_2 : idlEqP p 1 I ≤ b := by
    have := hI.1
    simp only [depAux_30, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this
    exact this
  have hCardBd14 : (t : ℝ) ≤ idlEqP p 1 I := not_lt.1 hI.2
  have hd0Aux : 0 ≤ idlEqP p 1 I := degNonneg (fun _ => zero_le_one) I
  have hm := monomialMemMul (rel p K n den num) (mvPolyAux_89 p K n den num) (((n : ℝ) - 1) * c)
    (fun v => by
      rcases h : v.1.1 with a | l
      · simp [mvPolyAux_89]
      · have := subfieldInvFun p K n α β den num c hden hnum l v.1.2 v.2
        simpa [natBd, mul_assoc] using this) I
  have hRelEq_5 : submodAux_57 p K n (idlEqP p 1 I) (rel p K n den num) ≤ maxIdealId p K n t b (rel p K n den num) :=
    Submodule.map_mono fun Q hQ => ⟨depIffSupp3.2 fun a ha => (depIffSupp2.1 hQ a ha).symm ▸ hCardBd14,
      depIffSupp.2 fun a ha => (depIffSupp2.1 hQ a ha).symm ▸ hIntegrableGt_2⟩
  have hpowA := (powBoundAux_511 hn hIntegrableGt_2 hden0Impl).2
  have hy := mulDep (depMem I hA) hpowA
  have hx := Submodule.mul_mem_mul (mul_le_mul' hRelEq_5 le_rfl hm) hy
  rw [mul_assoc] at hx
  have hle : ((n : ℝ) - 1) * c * idlEqP p 1 I + ((b : ℝ) - idlEqP p 1 I + n * (1 * c) * (b - idlEqP p 1 I)) ≤
      ((b + n * c * b : ℕ) : ℝ) := by
    push_cast
    have : 0 ≤ (c : ℝ) * idlEqP p 1 I := by positivity
    nlinarith
  have hfI : f I = ev K _ (mvPolyAux_89 p K n den num) (monomial I 1) * (D p K I A *
      (wittVector_30 p K n (β := β) den).coeff 0 ^ (n * (p ^ (n - 1) * b - depAux_2 p I))) := by
    simp only [hf]
    ring
  rw [hfI]
  exact mul_le_mul' le_rfl ((depBound_7 _ _).trans fun Q hQ => qMemDep_9 hQ hle) hx
end Arithmetic.submoduleMatrix.ConstSaturation
end
end

/- P.M48956 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
section Inverse
variable {p : ℕ} [Fact p.Prime]
/-- 化简左端为 t ^ n - (-y) ^ n。 -/ theorem rangeEqPow_4 {A : Type*} [CommRing A] (t y : A) (n : ℕ) :
    (t + y) * ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i = t ^ n - (-y) ^ n := by
  have h := geom_sum₂_mul (-y) t n
  have e : ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i =
      ∑ i ∈ Finset.range n, (-y) ^ i * t ^ (n - 1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [neg_pow]; ring
  rw [e]
  linear_combination (-1 : A) * h
/-- 给出 D * wittVector_15 n D 的等价表达式。 -/ theorem wittVectorEq_45 {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    D * wittVector_15 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := rangeEqPow_4 (WittVector.teichmuller p (D.coeff 0))
    (D - WittVector.teichmuller p (D.coeff 0)) n
  have e : WittVector.teichmuller p (D.coeff 0) + (D - WittVector.teichmuller p (D.coeff 0)) = D := by abel
  rw [e] at h
  exact h
/-- 化简左端为 0。 -/ theorem wittVectorEqZero_8 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) {j : ℕ}
    (hj : j < n) : ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n).coeff j = 0 := by
  have h1 : WVD.ToSum.Z 1 (-(D - WittVector.teichmuller p (D.coeff 0))) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    show WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
    rw [map_neg, map_sub]
    show -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]
  have hpowA : ∀ m : ℕ, WVD.ToSum.Z m ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ m) := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih => rw [pow_succ]; exact WVD.ToSum.Z.mul ih h1
  exact hpowA n j hj
/-- 证明两侧 truncate 的值相同。 -/ theorem wittVectorEq_33 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * wittVector_15 n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) =
      WittVector.truncate n (0 : WittVector p S) :=
    DepVec.wittIffCoeff.2 fun j hj => by
      rw [WittVector.zero_coeff]; exact wittVectorEqZero_8 n D hj
  rw [wittVectorEq_45, map_sub, hz, map_zero, sub_zero]
/-- 给出 WittVector.map f (wittVector_15 n D) 的等价表达式。 -/ theorem wittVectorEq_43 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ) (D : WittVector p S) :
    WittVector.map f (wittVector_15 n D) = wittVector_15 n (WittVector.map f D) := by
  simp only [wittVector_15, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]
/-- 证明两侧 truncate 的值相同。 -/ theorem wittVectorEq_105 {S : Type} [CommRing S] {m : ℕ} (hm : 0 < m) (n : ℕ) {D D' : WittVector p S}
    (h : WittVector.truncate m D = WittVector.truncate m D') :
    WittVector.truncate m (wittVector_15 n D) = WittVector.truncate m (wittVector_15 n D') := by
  have h0 : D.coeff 0 = D'.coeff 0 := DepVec.wittIffCoeff.1 h 0 hm
  simp only [wittVector_15, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, h, h0]
/-- 证明维特分量所需的滤过条件。 -/ theorem wittVector_55 {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : WVD.AnalyticAtH Φ 1 m D) : WVD.AnalyticAtH Φ ((n : ℤ) - 1) m (wittVector_15 n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : WVD.AnalyticAtH Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := WVD.AnalyticAtH.lamVec h0
  have hs : WVD.AnalyticAtH Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.exAlgClos
  have hneg : WVD.AnalyticAtH Φ 0 m (-1 : WittVector p S) := (WVD.AnalyticAtH.ackMem (Φ := Φ) (m := m)).exAlgClos
  refine WVD.AnalyticAtH.mprA fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).ofeqA (by omega)
end Inverse
section Grading
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
/-- 取值为 (p : ℤ) ^ v.1.2。 -/ def elimInrDep_3 {ι : Type} (dep : ι → ℕ) (v : inrE dep) : ℤ := (p : ℤ) ^ v.1.2
/-- 用子模定义 depAux_74。 -/ def depAux_74 {ι : Type} (dep : ι → ℕ) : WVD.MulSubgroups (psIdl K dep) where
  F γ := (weightedHomogeneousSubmodule K (elimInrDep_3 p dep) γ).toAddSubgroup
  one := show IsWeightedHomogeneous (elimInrDep_3 p dep) (1 : psIdl K dep) 0 from isWeightedHomogeneous_one K _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from IsWeightedHomogeneous.mul ha hb
/-- 证明两组条件等价。 -/ theorem depIffIsWeightedHomog {ι : Type} (dep : ι → ℕ) {P : psIdl K dep} {γ : ℤ} :
    P ∈ (depAux_74 p K dep).F γ ↔ IsWeightedHomogeneous (elimInrDep_3 p dep) P γ := Iff.rfl
/-- 证明 c • P ∈ (depAux_74 p K dep).F γ。 -/ theorem depMembership_32 {ι : Type} (dep : ι → ℕ) {γ : ℤ} (c : K) {P : psIdl K dep}
    (h : P ∈ (depAux_74 p K dep).F γ) : c • P ∈ (depAux_74 p K dep).F γ :=
  Submodule.smul_mem (weightedHomogeneousSubmodule K (elimInrDep_3 p dep) γ) c h
/-- 给出 Finsupp.weight (elimInrDep_3 p dep) a 的等价表达式。 -/ theorem finsuppEqDep_2 {ι : Type} {dep : ι → ℕ} (a : ProjH dep) :
    Finsupp.weight (elimInrDep_3 p dep) a = (depAux_2 p a : ℤ) := by
  rw [depAux_2, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [elimInrDep_3]
/-- 证明维特分量所需的滤过条件。 -/ theorem depAevalEq {ι : Type} (dep : ι → ℕ) (l : ι) (m : ℕ) :
    WVD.AnalyticAtH (depAux_74 p K dep) 1 m (aevalId p dep K l) := fun j _ => by
  by_cases h : j < dep l
  · rw [DepVec.aevalIdL h, one_mul]
    exact (depIffIsWeightedHomog p K dep).2 (isWeightedHomogeneous_X K _ _)
  · have h0 : (aevalId p dep K l).coeff j = 0 := by simp [aevalId, WittVector.coeff_mk, h]
    rw [h0]; exact zero_mem _
end Grading
section ConeClosedBallCondition
variable {S : Type} [CommRing S]
/-- 归纳得 x ^ e ∈ Φ.F (e * γ)。 -/ theorem powMemMul_2 (Φ : WVD.MulSubgroups S) {x : S} {γ : ℤ} (hx : x ∈ Φ.F γ) (e : ℕ) : x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    have h := Φ.mul ih hx
    rwa [show (e : ℤ) * γ + γ = ((e + 1 : ℕ) : ℤ) * γ by push_cast; ring] at h
/-- 归纳得左端属于 Φ.F (∑ i ∈ s, (e i : ℤ) * γ i)。 -/ theorem prodMemSum (Φ : WVD.MulSubgroups S) {σ : Type*} (s : Finset σ) (f : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ i ∈ s, f i ∈ Φ.F (γ i)) : ∏ i ∈ s, f i ^ e i ∈ Φ.F (∑ i ∈ s, (e i : ℤ) * γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (powMemMul_2 Φ (h i (Finset.mem_insert_self _ _)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))
end ConeClosedBallCondition
section MvPolynomialAlgebraicIndependent
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
/-- 证明左端属于 Φ.F (γ * depAux_2 p a)。 -/ theorem depMemFinsupp {κ : Type} {dep : κ → ℕ} {S : Type} [CommRing S] [Algebra K S] (Φ : WVD.MulSubgroups S) {γ : ℤ}
    (z : Pt p κ S) (hz : ∀ l j, (z l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ j)) (a : ProjH dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (γ * depAux_2 p a) := by
  have hprodA := prodMemSum Φ a.support (fun v : inrE dep => (z v.1.1).coeff v.1.2) a
    (fun v => γ * (p : ℤ) ^ v.1.2) (fun v _ => hz _ _)
  have e : γ * (depAux_2 p a : ℤ) = ∑ v ∈ a.support, (a v : ℤ) * (γ * (p : ℤ) ^ v.1.2) := by
    rw [depAux_2, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [smul_eq_mul, Nat.cast_mul, Nat.cast_pow]; ring
  rw [e]
  show aeval (fun v : inrE dep => (z v.1.1).coeff v.1.2) (monomial a 1) ∈ _
  rw [aeval_monomial, map_one, one_mul]
  exact hprodA
/-- 给出代入值的等价表达式。 -/ theorem depEq_32 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (c : S)
    (y : Pt p ι S) (a : ProjH dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ depAux_2 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WVD.wittEqCoeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [depAux_2, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]
variable {n : ℕ}
/-- 给出 idlEqP p 1 a 的等价表达式。 -/ theorem sum14 {ι : Type} (a : ProjH fun _ : ι => n) :
    idlEqP p 1 a = (depAux_2 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [idlEqP, depAux_2, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [natBd, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring
/-- 证明 depAux_2 p a ≤ p ^ (n - 1) * k。 -/ theorem depLePow_9 {ι : Type} (hn : 0 < n) {a : ProjH fun _ : ι => n} {k : ℕ} (h : idlEqP p 1 a ≤ k) :
    depAux_2 p a ≤ p ^ (n - 1) * k := by
  rw [sum14] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp0 : (p : ℝ) ≠ 0 := hp.ne'
  simp only [Nat.add_sub_cancel]
  have e : (depAux_2 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) = (depAux_2 p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]; field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (depAux_2 p a : ℝ) ≤ (p : ℝ) ^ m * k)
/-- 证明 P 属于右端集合。 -/ theorem pMemSubmodDep_7 {ι : Type} {P : MatCoeffCarrier K n ι} {W : ℕ}
    (hP : P ∈ (depAux_74 p K (fun _ : ι => n)).F (W : ℤ)) :
    P ∈ smDep2 p _ K 1 ((W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport K {a | idlEqP p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  have hw : Finsupp.weight (elimInrDep_3 p _) a = (W : ℤ) := (depIffIsWeightedHomog p K _).1 hP (mem_support_iff.1 ha)
  rw [finsuppEqDep_2] at hw
  have hW : depAux_2 p a = W := by exact_mod_cast hw
  show idlEqP p 1 a = _
  rw [sum14, hW]
/-- 化简左端为 ((n * k : ℕ) : ℝ)。 -/ theorem powEqMul_30 (hn : 0 < n) (k : ℕ) :
    ((n * (p ^ (n - 1) * k) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = ((n * k : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring
end MvPolynomialAlgebraicIndependent
section Clear
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
/-- 证明 supportCoeff_11 p K n k R 属于右端集合。 -/ theorem supportCoeffMemDep {ζ : Type} (k : ℕ) (R : MatCoeffCarrier K n ζ) (hn : 0 < n) (hR : R ∈ smDep p _ K 1 k) :
    supportCoeff_11 p K n k R ∈ (depAux_74 p K (fun _ : Option ζ => n)).F ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
  have hR' : R ∈ restrictSupport K {a | idlEqP p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hz : ∀ (w : ζ) (j : ℕ), (aevalId p (fun _ : Option ζ => n) K (some w) *
      wittVector_15 n (aevalId p (fun _ : Option ζ => n) K none)).coeff j ∈
        (depAux_74 p K (fun _ : Option ζ => n)).F ((n : ℤ) * (p : ℤ) ^ j) := by
    intro w j
    have h := ((depAevalEq p K (fun _ : Option ζ => n) (some w) j).mul
      (wittVector_55 n (depAevalEq p K (fun _ : Option ζ => n) none j))) j le_rfl
    rwa [show (1 : ℤ) + ((n : ℤ) - 1) = n by ring] at h
  have h0 : (aevalId p (fun _ : Option ζ => n) K none).coeff 0 ∈ (depAux_74 p K (fun _ : Option ζ => n)).F 1 := by
    simpa using depAevalEq p K (fun _ : Option ζ => n) none 0 0 le_rfl
  refine AddSubgroup.sum_mem _ fun a ha => depMembership_32 p K _ _ ?_
  have hL : depAux_2 p a ≤ p ^ (n - 1) * k := depLePow_9 p hn (hR' ha)
  have hm := depMemFinsupp p K (depAux_74 p K (fun _ : Option ζ => n))
    (fun w => aevalId p (fun _ : Option ζ => n) K (some w) * wittVector_15 n (aevalId p (fun _ : Option ζ => n) K none)) hz a
  have h := (depAux_74 p K (fun _ : Option ζ => n)).mul (powMemMul_2 _ h0 (n * (p ^ (n - 1) * k - depAux_2 p a))) hm
  have e : ((n * (p ^ (n - 1) * k - depAux_2 p a) : ℕ) : ℤ) * 1 + (n : ℤ) * (depAux_2 p a : ℤ) =
      ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
    rw [mul_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hL]
  rwa [e] at h
/-- 给出 ev K _ x (supportCoeff_11 p K n k R) 的等价表达式。 -/ theorem supportCoeffEqCoeff_6 {ζ : Type} (k : ℕ) (R : MatCoeffCarrier K n ζ) (hn : 0 < n) (hR : R ∈ smDep p _ K 1 k)
    (S : Type) [CommRing S] [CharP S p] [Algebra K S] (x : Pt p (Option ζ) S) (y : Pt p ζ S)
    (hxy : ∀ w, x (some w) = x none * y w) :
    ev K _ x (supportCoeff_11 p K n k R) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  have hR' : R ∈ restrictSupport K {a | idlEqP p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hu : ∀ l, WittVector.truncate n (WittVector.map (ev K (fun _ : Option ζ => n) x : MatCoeffCarrier K n (Option ζ) →+* S)
      (aevalId p (fun _ : Option ζ => n) K l)) = WittVector.truncate n (x l) := fun l =>
    wittVecE2 (K := K) (dep := fun _ : Option ζ => n) x l
  have hd0Aux : ev K _ x ((aevalId p (fun _ : Option ζ => n) K none).coeff 0) = (x none).coeff 0 := by
    have h := DepVec.wittIffCoeff.1 (hu none) 0 hn
    simpa only [WittVector.map_coeff, AlgHom.coe_toRingHom, RingHom.coe_coe] using h
  have hz : ∀ w : ζ, WittVector.truncate n (Pt.map (ev K (fun _ : Option ζ => n) x : MatCoeffCarrier K n (Option ζ) →+* S)
      (fun w => aevalId p (fun _ : Option ζ => n) K (some w) * wittVector_15 n (aevalId p (fun _ : Option ζ => n) K none)) w) =
        WittVector.truncate n (WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) := by
    intro w
    show WittVector.truncate n (WittVector.map _ (_ * _)) = _
    rw [map_mul, wittVectorEq_43, map_mul, hu, wittVectorEq_105 hn n (hu none), ← map_mul, hxy,
      show x none * y w * wittVector_15 n (x none) = y w * (x none * wittVector_15 n (x none)) by ring, map_mul,
      wittVectorEq_33, ← map_mul, ← map_pow, mul_comm]
  have hmono : ∀ a : ProjH fun _ : ζ => n, ev K _ x (ev K _ (fun w => aevalId p (fun _ : Option ζ => n) K (some w) *
      wittVector_15 n (aevalId p (fun _ : Option ζ => n) K none)) (monomial a 1)) =
        (x none).coeff 0 ^ (n * depAux_2 p a) * ev K _ y (monomial a 1) := by
    intro a
    rw [sfE, evalId5L (z := Pt.map (ev K (fun _ : Option ζ => n) x : MatCoeffCarrier K n (Option ζ) →+* S) (fun w => aevalId p (fun _ : Option ζ => n) K
      (some w) * wittVector_15 n (aevalId p (fun _ : Option ζ => n) K none)))
      (z' := fun w => WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) hz,
      depEq_32, ← pow_mul]
  rw [supportCoeff_11, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hL : depAux_2 p a ≤ p ^ (n - 1) * k := depLePow_9 p hn (hR' ha)
  have e : n * (p ^ (n - 1) * k - depAux_2 p a) + n * depAux_2 p a = p ^ (n - 1) * (n * k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hL]; ring
  rw [map_smul, map_mul, map_pow, hd0Aux, hmono a,
    show monomial a (R.coeff a) = R.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm, ← mul_assoc, ← pow_add, e, ← pow_mul]
/-- 证明 supportCoeff_11 p K n k R 非零。 -/ theorem supportCoeffNeZero {ζ : Type} (k : ℕ) (R : MatCoeffCarrier K n ζ) (hn : 0 < n) (hR : R ∈ smDep p _ K 1 k) (h0 : R ≠ 0) :
    supportCoeff_11 p K n k R ≠ 0 := by
  intro hc
  letI : Algebra K (FractionRing (MatCoeffCarrier K n ζ)) :=
    ((algebraMap (MatCoeffCarrier K n ζ) (FractionRing (MatCoeffCarrier K n ζ))).comp (algebraMap K (MatCoeffCarrier K n ζ))).toAlgebra
  haveI : CharP (FractionRing (MatCoeffCarrier K n ζ)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (MatCoeffCarrier K n ζ))).injective p
  let φ : MatCoeffCarrier K n ζ →ₐ[K] FractionRing (MatCoeffCarrier K n ζ) :=
    { algebraMap (MatCoeffCarrier K n ζ) (FractionRing (MatCoeffCarrier K n ζ)) with commutes' := fun _ => rfl }
  have h := supportCoeffEqCoeff_6 p K n k R hn hR (FractionRing (MatCoeffCarrier K n ζ))
    (fun o => o.elim 1 (Pt.map (φ : MatCoeffCarrier K n ζ →+* FractionRing (MatCoeffCarrier K n ζ)) (aevalId p _ K)))
    (Pt.map (φ : MatCoeffCarrier K n ζ →+* FractionRing (MatCoeffCarrier K n ζ)) (aevalId p _ K)) (fun w => (one_mul _).symm)
  rw [hc, map_zero, ← sfE, depEqQ] at h
  simp only [Option.elim, WittVector.one_coeff_zero, one_pow, one_mul] at h
  have h' : algebraMap (MatCoeffCarrier K n ζ) (FractionRing (MatCoeffCarrier K n ζ)) R =
      algebraMap (MatCoeffCarrier K n ζ) (FractionRing (MatCoeffCarrier K n ζ)) 0 := by
    rw [map_zero]; exact h.symm
  exact h0 (IsFractionRing.injective _ _ h')
end Clear
/-- 证明条件 AvoidsCenters。 -/ theorem clear : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), Arithmetic.submoduleMatrix.RationalPointAux.AvoidsCenters p K n := by
  intro p _ K _ _ n
  unfold Arithmetic.submoduleMatrix.RationalPointAux.AvoidsCenters
  intro ζ _ k R hn hR
  refine ⟨supportCoeff_11 p K n k R, ?_, supportCoeffNeZero p K n k R hn hR, ?_⟩
  · have h := pMemSubmodDep_7 p K (supportCoeffMemDep p K n k R hn hR)
    rwa [powEqMul_30 p hn] at h
  · intro S _ _ x y _ hxy
    haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    exact supportCoeffEqCoeff_6 p K n k R hn hR S x y hxy
end Arithmetic.submoduleMatrix.ConstSaturation
end
end

/- P.M59555 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open Arithmetic.submoduleMatrix.Core NumberField
/-- 要求存在 n 使 pMemIdeal w q y = n。 -/ def NumFieldIsGaloisCond_11 : Prop := ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : PrA L) (q : ℕ) (y : L),
  Over w q → (∀ h, ValCond_2 w h → h y = y) → ∃ n : ℤ, pMemIdeal w q y = n
end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
end
end

end
