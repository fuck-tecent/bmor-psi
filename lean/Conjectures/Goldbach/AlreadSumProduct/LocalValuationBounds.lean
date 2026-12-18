import Conjectures.Goldbach.AlreadSumProduct.BlowupSubstitution3
import Conjectures.Goldbach.AlreadSumProduct.CharacteristicPElimination5
import Conjectures.Goldbach.AlreadSumProduct.WittTaylorExpansion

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

/-! 控制局部赋值与消失阶。 -/

/- P.M56443 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.Loc
open Polynomial APF.PPM.WCP Arithmetic.submoduleMatrix.Core
/-- 要求存在 t 等，使所列约束同时成立。 -/ def MonicNatDegreeCond_8 : Prop :=
  ∀ (B : Type) [CommRing B] (m a : B[X]), m.Monic → ∃ (t : B) (g : B[X]), g.natDegree ≤ m.natDegree ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] (χ : B →+* R) (ι : Type) [Fintype ι] (ρ : ι → R),
      Function.Injective ρ → m.map χ = ∏ i, (X - C (ρ i)) →
      χ t = ∑ i, a.eval₂ χ (ρ i) ∧ g.map χ = ∏ i, (X - C (a.eval₂ χ (ρ i)))) ∧
    ∀ (R : Type) [CommRing R] (χ : B →+* R), IsUnit (χ (g.coeff 0)) → IsCoprime (m.map χ) (a.map χ)
/-- 汇集 s、polyMvP 等数据。 -/ structure MatrixAux (R η ζ A : Type) (E : ζ → Type) where
  s : ∀ i, A → E i
  polyMvP : ∀ i, E i → R
  ep' : ∀ i, E i → R
  z : ∀ i, E i → R
  epImpl : A → R
  be : A → R
  aLePow : A → R
  y : η → A → R
  ia : ζ → A → R
  ib : ζ → A → R
  vp : R
  β : R
  fldNorm : R
namespace MatrixAux
variable {R η ζ A : Type} {E : ζ → Type} [CommRing R] [Fintype η] [Fintype ζ] [Fintype A]
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (T : MatrixAux R η ζ A E)
/-- 用有限积定义 g'。 -/ def g' (i : ζ) (σ : E i) : R := ∏ σ' ∈ Finset.univ.erase σ, (T.polyMvP i σ - T.polyMvP i σ')
/-- 用有限和定义 zeroNeEval。 -/ def zeroNeEval (i : ζ) (a : E i → R) : R[X] := ∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (T.polyMvP i σ'))
/-- 用积定义 matrixAux_43。 -/ def matrixAux_43 : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → R := fun j a => T.epImpl a *
  j.elim ![1, T.vp, T.aLePow a] (Sum.elim (T.y · a) fun v => ![T.polyMvP v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)
/-- 规定所列各项有限和条件。 -/ def SrLam (k₁ k₂ : ℕ) : Prop :=
  (∀ i a, T.ia i a * T.g' i (T.s i a) = T.vp ∧ T.ib i a * (T.ep' i (T.s i a) * T.g' i (T.s i a)) = T.vp) ∧
    (∀ a, T.aLePow a * T.β * T.vp ^ (k₁ + 1) = T.be a) ∧ T.fldNorm * ∑ a, T.epImpl a ^ k₂ = T.vp
/-- 用系数定义 fmA。 -/ def fmA : Set R :=
  {t | t = T.fldNorm ∨
    (∃ i k, t = (∏ σ, (X - C (T.polyMvP i σ))).coeff k ∨ t = (T.zeroNeEval i (T.ep' i)).coeff k ∨
      t = (T.zeroNeEval i (T.ep' i * T.z i)).coeff k) ∨
    (∃ j k, t = (∏ a, (X - C (T.matrixAux_43 j a))).coeff k) ∨
    ∃ μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ, (∀ j, μ j < Fintype.card A) ∧ t = ∑ a, ∏ j, T.matrixAux_43 j a ^ μ j}
end MatrixAux
/-- 给出有限和的等价表达式。 -/ def UnivEraseCond : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] [DecidableEq ι] (θ a : ι → R) (i : ι),
    (∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (θ σ'))).eval (θ i) =
      a i * ∏ σ' ∈ Finset.univ.erase i, (θ i - θ σ')
/-- 规定左端属于 FAux (k + ∑ a, μ a + 1)。 -/ def SubmodMonotoneCond : Prop :=
  ∀ (K S : Type) [Field K] [CommRing S] [Algebra K S] (FAux : ℕ → Submodule K S) (η ι : Type) [Fintype η] [Fintype ι]
    (y : η → ι → S), Monotone FAux → (1 : S) ∈ FAux 0 → (∀ a b, FAux a * FAux b ≤ FAux (a + b)) →
    (∀ a k, (∏ i, (X - C (y a i))).coeff k ∈ FAux 1) →
    (∀ μ : η → ℕ, (∀ a, μ a < Fintype.card ι) → ∑ i, ∏ a, y a i ^ μ a ∈ FAux 1) →
    ∀ (b : S) (k : ℕ) (μ : η → ℕ), b ∈ FAux k → ∑ i, b * ∏ a, y a i ^ μ a ∈ FAux (k + ∑ a, μ a + 1)
/-- 取值为 2 * c * (k + infPlace) + 1。 -/ def k2A (c infPlace k : ℕ) : ℕ := 2 * c * (k + infPlace) + 1
/-- 要求存在满足条件的理想 isAdicIdeal2。 -/ def PrimeCharPCond_158 : Prop :=
  ∀ δ n : ℕ, ∃ isAdicIdeal2 : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharP K p] [Field Ω] [Algebra K Ω] (infPlace k : ℕ) (η ζ A η' : Type)
    (E : ζ → Type) [Fintype η] [Fintype ζ] [Fintype A] [Nonempty A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (T : MatrixAux (WittVector p Ω) η ζ A E) (r : η' → WittVector p Ω) (c₀ : Ω) (R : psIdl K fun _ : η ⊕ ζ => n),
    0 < n → (∀ i, Fintype.card (E i) ≤ δ) → T.SrLam (isAdicIdeal2 * infPlace) (k2A isAdicIdeal2 infPlace k) → T.vp.coeff 0 ≠ 0 →
    T.fmA ⊆ Set.range r → R ∈ smDep p _ K 1 k → R ∈ smDep p _ K (Sum.elim 0 1) infPlace →
    (∀ a, c₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) →
    ∃ c₁ ∈ Arithmetic.V.UniformlyEncardCond.submodAux_17 p K n r (2 * k2A isAdicIdeal2 infPlace k + 2 : ℕ), c₀ = T.β.coeff 0 ^ p ^ (n - 1) * c₁
/-- 规定所列情形至少成立一种。 -/ def IntermediateFieldAdjoinCond_8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : psIdl (APF.ResGeo.PFC p) fun _ : σ => n) (R : psIdl (APF.ResGeo.PFC p) fun _ : ζ => n) (Ω : Type) [Field Ω]
    [Algebra (APF.ResGeo.PFC p) Ω] (j : psIdl (APF.ResGeo.PFC p) (fun _ : σ ⊕ ν => n) →ₐ[APF.ResGeo.PFC p] Ω)
    (y : Pt p ζ Ω), 0 < n → Function.Injective j →
    (MvPolynomial.aeval (Pt.map j.toRingHom (aevalId p _ _)) D).coeff 0 = 0 ∨
      ((∀ w, MvPolynomial.aeval (Pt.map j.toRingHom (aevalId p _ _)) D * y w =
          MvPolynomial.aeval (Pt.map j.toRingHom (aevalId p _ _)) (b w)) ∧
        ev _ _ (fun l => Pt.map j.toRingHom (aevalId p (fun _ : σ ⊕ ν => n) (APF.ResGeo.PFC p)) (.inl l)) Q₀ =
          (Pt.map j.toRingHom (aevalId p (fun _ : σ ⊕ ν => n) (APF.ResGeo.PFC p)) (.inr i)).coeff 0 ^ p ^ (n - 1) *
            ev _ _ y R) →
    SubfieldIsUnitCond p n D b i Q₀ R
end Arithmetic.submoduleMatrix.Loc
end
end

/- P.M20894 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.Loc
open Polynomial NumberField APF.PPM.WCP Arithmetic.submoduleMatrix.Core
/-- 汇集 D、vp 等数据。 -/ structure MvPSr (B : Type) [CommRing B] (η ζ : Type) where
  D : B
  vp : B
  β : B
  W : B[X]
  be : B[X]
  e : B[X]
  y : η → B[X]
  polyMvP : ζ → B[X]
  idealMvPolynomial : ζ → B[X]
  zzA : ζ → B[X]
  θ : ζ → B[X]
  e' : ζ → B[X]
/-- 汇集 Θ、ρ 等数据。 -/ structure MvPSr.InjNat {B η ζ : Type} [CommRing B] (𝒞 : MvPSr B η ζ) {R : Type} [CommRing R] (χ : B →+* R) (A : Type)
    (E : ζ → Type) [Fintype A] [∀ i, Fintype (E i)] where
  Θ : A → R
  ρ : ∀ i, E i → R
  s : ∀ i, A → E i
  inj : Function.Injective Θ ∧ ∀ i, Function.Injective (ρ i)
  oneLtLog : 𝒞.W.map χ = ∏ a, (X - C (Θ a)) ∧ ∀ i, (𝒞.idealMvPolynomial i).map χ = ∏ σ, (X - C (ρ i σ))
  polyMvP : ∀ i a, (𝒞.polyMvP i).eval₂ χ (Θ a) = ρ i (s i a)
section
variable {B η ζ R A : Type} {E : ζ → Type} [CommRing B] [CommRing R] [Fintype A] [∀ i, Fintype (E i)]
  {𝒞 : MvPSr B η ζ} {χ : B →+* R} (S : 𝒞.InjNat χ A E)
/-- 规定 T.s = S.s 等条件。 -/ def MvPSr.InjNat.SignVec (T : MatrixAux R η ζ A E) : Prop :=
  T.s = S.s ∧ T.vp = χ 𝒞.vp ∧ T.β = χ 𝒞.β ∧
    (∀ i σ, T.polyMvP i σ = (𝒞.θ i).eval₂ χ (S.ρ i σ) ∧ T.ep' i σ = (𝒞.e' i).eval₂ χ (S.ρ i σ) ∧
      χ 𝒞.D * T.z i σ = (𝒞.zzA i).eval₂ χ (S.ρ i σ)) ∧
    ∀ a, T.epImpl a = 𝒞.e.eval₂ χ (S.Θ a) ∧ χ 𝒞.D * T.be a = 𝒞.be.eval₂ χ (S.Θ a) ∧
      ∀ j, χ 𝒞.D * T.y j a = (𝒞.y j).eval₂ χ (S.Θ a)
/-- 规定 χ 𝒞.D ≠ 0 等条件。 -/ def MvPSr.InjNat.GeneralPositionA (k₂ : ℕ) : Prop :=
  χ 𝒞.D ≠ 0 ∧ χ 𝒞.vp ≠ 0 ∧ χ 𝒞.β ≠ 0 ∧ (∀ i, Function.Injective fun σ => (𝒞.θ i).eval₂ χ (S.ρ i σ)) ∧
    (∀ i σ, (𝒞.e' i).eval₂ χ (S.ρ i σ) ≠ 0) ∧ ∑ a, 𝒞.e.eval₂ χ (S.Θ a) ^ k₂ ≠ 0
end
/-- 规定所列各项理想条件。 -/ def IsDomIsUnit {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : MvPSr B η ζ) (k₁ k₂ : ℕ) {M : ℕ} (D' : B) (N : ℕ)
    (b : Fin M → B) : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (χ : B →+* R),
    (IsUnit (χ D') → IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.idealMvPolynomial i).map χ).Separable) ∧
    ∀ (A : Type) (E : ζ → Type) [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.InjNat χ A E),
      (S.GeneralPositionA k₂ → χ D' ≠ 0) ∧
      (IsUnit (χ D') → ∃ (T : MatrixAux R η ζ A E) (r : Fin M → R), S.SignVec T ∧ T.SrLam k₁ k₂ ∧
        (∀ a, χ D' ^ N * r a = χ (b a)) ∧ Set.range r = T.fmA)
/-- 要求存在 D' 等，使所列约束同时成立。 -/ def MonicCond : Prop :=
  ∀ (B η ζ : Type) [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : MvPSr B η ζ) (k₁ k₂ : ℕ), 𝒞.W.Monic → (∀ i, (𝒞.idealMvPolynomial i).Monic) →
    ∃ (D' : B) (M N : ℕ) (b : Fin M → B), IsDomIsUnit 𝒞 k₁ k₂ D' N b
/-- 用θ定义 inlCone。 -/ def MvPSr.inlCone {B η ζ : Type} [CommRing B] (𝒞 : MvPSr B η ζ) (θ e' : ζ → B[X]) (e : B[X]) (vp β : B) : MvPSr B η ζ :=
  { 𝒞 with θ := θ, e' := e', e := e, vp := vp, β := β }
/-- 用Θ定义 inlCone。 -/ def MvPSr.InjNat.inlCone {B η ζ : Type} [CommRing B] {𝒞 : MvPSr B η ζ} {R : Type} [CommRing R] {χ : B →+* R} {A : Type}
    {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.InjNat χ A E) (θ e' : ζ → B[X]) (e : B[X]) (vp β : B) :
    (𝒞.inlCone θ e' e vp β).InjNat χ A E :=
  { Θ := S.Θ, ρ := S.ρ, s := S.s, inj := S.inj, oneLtLog := S.oneLtLog, polyMvP := S.polyMvP }
/-- 规定所列各项对数高度条件。 -/ def MatDer {ζ : Type} (δ : ℕ) (h : ℝ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : Prop :=
  (∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ ∧ ∀ k, Height.logHeight₁ (a.coeff k) ≤ h) ∧
    Height.logHeight₁ vp ≤ h ∧ Height.logHeight₁ β ≤ h
/-- 区分条件成立与否，分段定义 ofRealEq_2。 -/ def ofRealEq_2 (δ : ℕ) (multiplicityLeMul : Bool) : ℕ := if multiplicityLeMul then δ * (δ + 1) ^ 4 else 0
/-- 要求存在满足条件的自然数 cN。 -/ def NumFieldIsGaloisCond_49 : Prop :=
  ∀ δ k₁ k₂ : ℕ, 0 < k₂ → ∃ cN : ℕ, ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : MvPSr ℚ η ζ)
    (S : 𝒞.InjNat (algebraMap ℚ L) A E) (a₀ : A) (multiplicityLeMul : Bool) (Ps : Finset ℕ) (w : ℕ → PrA L) (rulesImpl : ℕ → ℕ),
    Nat.card (L ≃ₐ[ℚ] L) ≤ δ → Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → 𝒞.D ≠ 0 →
    let v : ℚ[X] → L → L := fun a x => aeval x a / (𝒞.D : L)
    (∀ q ∈ Ps, Over (w q) q ∧ BddDegA S.Θ (w q) q (rulesImpl q) ∧ (∀ i, BddDegA (S.ρ i) (w q) q (rulesImpl q)) ∧
      (∀ a, WithTopCond (w q) q (-rulesImpl q) (v 𝒞.be (S.Θ a)) ∧ ∀ j, WithTopCond (w q) q (-rulesImpl q) (v (𝒞.y j) (S.Θ a))) ∧
      (∀ i σ, WithTopCond (w q) q (-rulesImpl q) (v (𝒞.zzA i) (S.ρ i σ))) ∧
      (∀ j, WithTopCond (w q) q 0 (v (𝒞.y j) (S.Θ a₀))) ∧ (∀ i, WithTopCond (w q) q 0 (v (𝒞.zzA i) (S.ρ i (S.s i a₀)))) ∧
      (w q).valuation L ((q : L) ^ rulesImpl q) ≤ (w q).valuation L (v 𝒞.be (S.Θ a₀)) ∧
      (multiplicityLeMul = false → δ < q ∧ ∀ i, ValSubringIdealCond (w q) (S.ρ i (S.s i a₀)))) →
    ∃ θ e' e vp β, MatDer δ (cN * (1 + ∑ q ∈ Ps, (rulesImpl q + 1) * Real.log q)) θ e' e vp β ∧
      (S.inlCone θ e' e vp β).GeneralPositionA k₂ ∧ ∀ q ∈ Ps,
        (∀ T, (S.inlCone θ e' e vp β).SignVec T → T.SrLam k₁ k₂ → ∀ t ∈ T.fmA, WithTopCond (w q) q 0 t) ∧
        pMemIdeal (w q) q (v 𝒞.be (S.Θ a₀)) - 1 - ofRealEq_2 δ multiplicityLeMul * (k₁ + 1) ≤ padicValRat q β
/-- 要求存在满足条件的自然数 cN。 -/ def NumFieldIsGaloisCond_45 : Prop :=
  ∀ δ k₁ k₂ c : ℕ, 0 < k₂ → ∃ cN : ℕ, ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : MvPSr ℚ η ζ)
    (S : 𝒞.InjNat (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.zzA i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.zzA i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, MatDer δ (cN * (B + 1)) θ e' e vp β ∧ (S.inlCone θ e' e vp β).GeneralPositionA k₂ ∧
      (∀ T, (S.inlCone θ e' e vp β).SignVec T → T.SrLam k₁ k₂ → ∀ t ∈ T.fmA, ‖τ t‖ ≤ Real.exp (cN * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀)
/-- 要求存在满足条件的自然数 e。 -/ def MvPolyMonicCond_4 : Prop :=
  ∀ (γ ι : Type) [Fintype γ] [Fintype ι] (m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (k : ℕ), m.Monic → ∃ e : ℕ,
    ∀ (J : ℝ) (c : γ → ℤ) (t : ι → ℚ), 1 ≤ J → (∀ g, intHt (c g) ≤ J) → (∀ l, Height.logHeight₁ (t l) ≤ k * J) →
    ∃ V : ℕ, 0 < V ∧ Real.log V ≤ e * J ∧ ∀ (L : Type) [Field L] [NumberField L] (x : L),
      sub4 c (fun l => (t l : L)) x m = 0 → IsIntegral ℤ (V * sub4 c (fun l => (t l : L)) x a) ∧
        house (V * sub4 c (fun l => (t l : L)) x a) ≤ Real.exp (e * J)
/-- 要求存在 N 使 0 < N。 -/ def NumFieldFinrankCond_123 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (δ : ℕ) (x : L) (H : ℝ), Module.finrank ℚ L ≤ δ → IsIntegral ℤ x → x ≠ 0 →
    0 ≤ H → house x ≤ Real.exp H →
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ IsIntegral ℤ (N / x) ∧ ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ x‖
/-- 规定 WithTopCond 的适用条件。 -/ def NumFieldOverCond_3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : PrA L) (q V : ℕ) (x : L), Over w q → 0 < V →
    IsIntegral ℤ ((V : L) * x) → WithTopCond w q (-(padicValNat q V : ℤ)) x
/-- 以 Real.log V 作为有限和的上界。 -/ def PrimePadicValNatCond : Prop :=
  ∀ (V : ℕ) (Ps : Finset ℕ), 0 < V → (∀ q ∈ Ps, q.Prime) → ∑ q ∈ Ps, (padicValNat q V : ℝ) * Real.log q ≤ Real.log V
/-- 要求存在满足所列约束的 k。 -/ def MvPolyCond_29 : Prop :=
  ∀ (γ ι : Type) [Fintype γ] (F : MvPolynomial (γ ⊕ ι) ℤ), ∃ k, ∀ Q, ∃ J₀ Q' : ℕ, ∀ (J : ℝ) (c : γ → ℤ), J₀ ≤ J →
    (∀ g, Q' * intHt (c g) ≤ J) → CharZeroH k Q J (polynomialAlgNumbers c MvPolynomial.X F)
end Arithmetic.submoduleMatrix.Loc
end
end

/- P.M93978 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.Loc
open Polynomial NumberField APF APF.PPM.WCP Arithmetic.submoduleMatrix.Core
/-- 用ζ定义 Yv。 -/ abbrev Yv (ζ : Type) (δ : ℕ) : Type := (ζ × Fin 2 × Fin δ) ⊕ Fin δ ⊕ Fin 2
/-- 取值为 ν ⊕ Unit ⊕ Option φ × Yv ζ δ。 -/ abbrev ArithmeticSubmoduleMatrixCarrier (ν ζ φ : Type) (δ : ℕ) : Type := ν ⊕ Unit ⊕ Option φ × Yv ζ δ
/-- 取值为 .inr (.inr (.inr (f, v)))。 -/ def evalEqUniv {σ ν ζ φ : Type} {δ : ℕ} (f : Option φ) (v : Yv ζ δ) : σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ := .inr (.inr (.inr (f, v)))
/-- 取值为 Sum.map id .inl。 -/ def toLexE {σ ν ζ φ : Type} {δ : ℕ} : σ ⊕ ν → σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ := Sum.map id .inl
/-- 用理想定义 mvPolyAux_151。 -/ def mvPolyAux_151 {γ σ ν η ζ φ : Type} (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ) (δ : ℕ) (f : Option φ) :
    MvPSr (MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ) η ζ :=
  let up := (MvPolynomial.rename (R := ℤ) (Sum.map id (toLexE (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  let g := f.getD 𝒜.inf
  let V := fun v => MvPolynomial.X (R := ℤ) (Sum.inr (evalEqUniv (σ := σ) (ν := ν) f v) : γ ⊕ _)
  { D := up 𝒜.D, W := 𝒜.W.map up, be := (𝒜.be g).map up, y := fun j => (𝒜.y g j).map up,
    polyMvP := fun i => (𝒜.polyMvP g i).map up, idealMvPolynomial := fun i => (𝒜.idealMvPolynomial g i).map up, zzA := fun i => (𝒜.zzA g i).map up,
    vp := V (.inr (.inr 0)), β := V (.inr (.inr 1)), e := ∑ k : Fin δ, C (V (.inr (.inl k))) * X ^ (k : ℕ),
    θ := fun i => ∑ k : Fin δ, C (V (.inl (i, 0, k))) * X ^ (k : ℕ),
    e' := fun i => ∑ k : Fin δ, C (V (.inl (i, 1, k))) * X ^ (k : ℕ) }
/-- 用理想定义 ptsEq。 -/ def ptsEq {γ σ ν η ζ φ : Type} (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ) (g : φ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) : MvPSr ℚ η ζ :=
  { D := polynomialAlgNumbers c t 𝒜.D, W := 𝒜.W.map (polynomialAlgNumbers c t), be := (𝒜.be g).map (polynomialAlgNumbers c t), y := fun j => (𝒜.y g j).map (polynomialAlgNumbers c t),
    polyMvP := fun i => (𝒜.polyMvP g i).map (polynomialAlgNumbers c t), idealMvPolynomial := fun i => (𝒜.idealMvPolynomial g i).map (polynomialAlgNumbers c t),
    zzA := fun i => (𝒜.zzA g i).map (polynomialAlgNumbers c t), vp := 1, β := 1, e := 1, θ := fun _ => 1, e' := fun _ => 1 }
/-- 汇集 deg、size 等数据。 -/ structure AlgNumFieldDegPadicValNatData {γ σ ν η ζ φ : Type} (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
    (L : Type) [Field L] [NumberField L] (ϑ : L) : Prop where
  deg : 𝒜.W.natDegree ≤ δ ∧ ∀ f i, (𝒜.idealMvPolynomial f i).natDegree ≤ δ
  size : 1 ≤ J ∧ (∀ g, intHt (c g) ≤ J) ∧ ∀ l, Height.logHeight₁ (t l) ≤ k * J
  theoremProved : 𝒜.ValConj c ∧ polynomialAlgNumbers c t 𝒜.D ≠ 0 ∧ ∀ f i, ((𝒜.idealMvPolynomial f i).map (polynomialAlgNumbers c t)).Separable
  field : Nat.card (L ≃ₐ[ℚ] L) ≤ δ ∧ (𝒜.W.map (polynomialAlgNumbers c (AlgA.homCoords t L))).Splits ∧
    (∀ f i, ((𝒜.idealMvPolynomial f i).map (polynomialAlgNumbers c (AlgA.homCoords t L))).Splits) ∧ sub4 c (AlgA.homCoords t L) ϑ 𝒜.W = 0
  ne : ∀ f, 𝒜.toSubmodAlg c t ϑ f ≠ 0
/-- 要求存在满足条件的自然数 e。 -/ def PairComm : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ) (δ k : ℕ)
    (g : φ), ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L),
    AlgNumFieldDegPadicValNatData 𝒜 δ k J c t L ϑ →
    ∃ (A : Type) (E : ζ → Type) (_ : Fintype A) (_ : ∀ i, Fintype (E i)) (_ : ∀ i, DecidableEq (E i))
      (S : (ptsEq 𝒜 g c t).InjNat (algebraMap ℚ L) A E) (a₀ : A) (V : ℕ),
      S.Θ a₀ = ϑ ∧ Fintype.card A ≤ δ ∧ (∀ i, Fintype.card (E i) ≤ δ) ∧ 0 < V ∧ Real.log V ≤ e * J ∧
      (∀ (w : PrA L) (q : ℕ), Over w q →
        let v : ℚ[X] → L → L := fun a x => aeval x a / ((ptsEq 𝒜 g c t).D : L)
        BddDegA S.Θ w q (padicValNat q V) ∧ (∀ i, BddDegA (S.ρ i) w q (padicValNat q V)) ∧
        (∀ a, WithTopCond w q (-(padicValNat q V : ℤ)) (v (ptsEq 𝒜 g c t).be (S.Θ a)) ∧
          ∀ j, WithTopCond w q (-(padicValNat q V : ℤ)) (v ((ptsEq 𝒜 g c t).y j) (S.Θ a))) ∧
        (∀ i σ, WithTopCond w q (-(padicValNat q V : ℤ)) (v ((ptsEq 𝒜 g c t).zzA i) (S.ρ i σ))) ∧
        w.valuation L ((q : L) ^ padicValNat q V) ≤ w.valuation L (v (ptsEq 𝒜 g c t).be (S.Θ a₀))) ∧
      ∀ τ : L →+* ℂ,
        let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / ((ptsEq 𝒜 g c t).D : L))‖
        (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp (e * J) ∧ v (ptsEq 𝒜 g c t).be (S.Θ a) ≤ Real.exp (e * J) ∧
          (∀ j, v ((ptsEq 𝒜 g c t).y j) (S.Θ a) ≤ Real.exp (e * J)) ∧
          ∀ a' ≠ a, Real.exp (-(e * J)) ≤ ‖τ (S.Θ a - S.Θ a')‖) ∧
        (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp (e * J) ∧ v ((ptsEq 𝒜 g c t).zzA i) (S.ρ i σ) ≤ Real.exp (e * J) ∧
          ∀ σ' ≠ σ, Real.exp (-(e * J)) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) ∧
        Real.exp (-(e * J)) ≤ v (ptsEq 𝒜 g c t).be (S.Θ a₀)
/-- 要求存在满足条件的理想 isAdicIdeal2。 -/ def AlgInfinitePlaceCond_3 : Prop :=
  ∀ δ n : ℕ, ∃ isAdicIdeal2 : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype η] [Fintype ζ] (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ) (infPlace k M N : ℕ)
    (f : Option φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ)
    (c : γ → ℤ) (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (ResGeo.PFC p) Ω]
    (x : Pt p (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ) Ω) (r : Pt p (Fin M) Ω) (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n)
    (R : psIdl (ResGeo.PFC p) fun _ : η ⊕ ζ => n),
    0 < n → 0 < 𝒜.W.natDegree → (∀ i, (𝒜.idealMvPolynomial (f.getD 𝒜.inf) i).natDegree ≤ δ) →
    IsDomIsUnit (mvPolyAux_151 𝒜 δ f) (isAdicIdeal2 * infPlace) (k2A isAdicIdeal2 infPlace k) D' N b → 𝒜.ValConj c →
    R ∈ smDep p _ _ 1 k → R ∈ smDep p _ _ (Sum.elim 0 1) infPlace → 𝒜.FpDual c p n (f.getD 𝒜.inf) Q₀ R →
    (polynomialAlgNumbers c x D').coeff 0 ≠ 0 → (∀ a, polynomialAlgNumbers c x D' ^ N * r a = polynomialAlgNumbers c x (b a)) →
    ∃ R' ∈ smDep p (fun _ : Fin M => n) (ResGeo.PFC p) 1 (2 * k2A isAdicIdeal2 infPlace k + 2 : ℕ),
      ev _ _ (fun l => x (.inl l)) Q₀ = (x (evalEqUniv f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R'
/-- 要求存在满足条件的自然数 e。 -/ def AlgMvPolyCond_3 : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N : ℕ) (g : φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ),
    0 < k₂ → IsDomIsUnit (mvPolyAux_151 𝒜 δ (some g)) k₁ k₂ D' N b → ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (w : Nat.Primes → PrA L),
      AlgNumFieldDegPadicValNatData 𝒜 δ k J c t L ϑ → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
      (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.eisensteinSeriesUpperHalfPlane c t ϑ g i) ≤ 1) ∧
        (∀ i, (w q).valuation L (𝒜.toSubmodAux c t ϑ g i) ≤ 1) ∧
        (𝒜.multiplicityLeMul g = false → δ < (q : ℕ) ∧ ∀ i, ValSubringIdealCond (w q) (𝒜.nodeA c t ϑ g i))) →
      ∃ Y : Yv ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        (∀ q ∈ Ps, pMemIdeal (w q) q (𝒜.toSubmodAlg c t ϑ g) - 1 - ofRealEq_2 δ (𝒜.multiplicityLeMul g) * (k₁ + 1) ≤
          padicValRat q (Y (.inr (.inr 1)))) ∧
        ∀ t' : σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ → ℚ, t' ∘ toLexE = t → (∀ v, t' (evalEqUniv (some g) v) = Y v) →
          polynomialAlgNumbers c t' D' ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, 0 ≤ padicValRat q (polynomialAlgNumbers c t' (b a) / polynomialAlgNumbers c t' D' ^ N)
/-- 要求存在满足条件的自然数 e。 -/ def AlgMvPolyCond_5 : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N : ℕ) (D' : MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ),
    0 < k₂ → IsDomIsUnit (mvPolyAux_151 𝒜 δ none) k₁ k₂ D' N b → ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (τ : L →+* ℂ) (h : ℝ),
      AlgNumFieldDegPadicValNatData 𝒜 δ k J c t L ϑ → 0 ≤ h → (∀ i, ‖τ (𝒜.eisensteinSeriesUpperHalfPlane c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      (∀ i, ‖τ (𝒜.toSubmodAux c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      ∃ Y : Yv ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        |(Y (.inr (.inr 1)) : ℝ)| ≤ 2 * ‖τ (𝒜.toSubmodAlg c t ϑ 𝒜.inf)‖ ∧
        ∀ t' : σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ → ℚ, t' ∘ toLexE = t → (∀ v, t' (evalEqUniv none v) = Y v) →
          polynomialAlgNumbers c t' D' ≠ 0 ∧ ∀ a, |((polynomialAlgNumbers c t' (b a) / polynomialAlgNumbers c t' D' ^ N : ℚ) : ℝ)| ≤ Real.exp (e * (h + 1))
end Arithmetic.submoduleMatrix.Loc
end
end

/- P.M10469 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.Loc
/-- 规定条件 MonicCond。 -/ def MonicCondCond_2 : Prop := MonicNatDegreeCond_8 → MonicCond
/-- 规定条件 PrimeCharPCond_158。 -/ def ArithCond_263 : Prop :=
  Arithmetic.V.UniformlyEncardCond.PrimeCharPCond_2 → Arithmetic.V.UniformlyEncardCond.PrimeCharPCond_123 → Arithmetic.V.UniformlyEncardCond.PrimeCharPCond_41 → UnivEraseCond → SubmodMonotoneCond → PrimeCharPCond_158
/-- 规定条件 NumFieldIsGaloisCond_24。 -/ def ArithSubmodMatrixCond_35 : Prop := NumFieldIsGaloisCond_3 → NumFieldIsGaloisCond_24
/-- 规定条件 NumFieldIsGaloisCond_19。 -/ def ArithSubmodMatrixCond_29 : Prop := NumFieldIsGaloisCond_3 → MvPolyTotalDegreeCond_8 → NumFieldIsGaloisCond_31 → DepLamCond → CharZeroTrdegCond_2 → NumFieldSubgroupCond → NumFieldIsGaloisCond_19
/-- 规定条件 NumFieldOverCond。 -/ def ArithSubmodMatrixCond_28 : Prop := NumFieldOverCond_5 → NumFieldOverCond_7 → NumFieldOverCond
/-- 规定条件 NumFieldIsGaloisCond_49。 -/ def ArithSubmodMatrixCond_31 : Prop :=
  NumFieldOverCond_4 → NumFieldIsGaloisCond_3 → NumFieldOverCond_5 → NumFieldOverCond_7 → DepLamCond → NumFieldIsGaloisCond_19 → NumFieldIsGaloisCond_24 → NumFieldOverCond → NumFieldIsGaloisCond_49
/-- 规定条件 NumFieldIsGaloisCond_45。 -/ def ArithSubmodMatrixCond_33 : Prop := NumFieldIsGaloisCond_3 → NumFieldStarRingEndCond → NumFieldIsGaloisCond_45
/-- 规定条件 PairComm。 -/ def ArithSubmodMatrixCond_26 : Prop := MvPolyMonicCond_4 → NumFieldFinrankCond_123 → NumFieldOverCond_3 → PairComm
/-- 规定条件 AlgInfinitePlaceCond_3。 -/ def ArithCond_413 : Prop := PrimeCharPCond_158 → Arithmetic.V.UniformlyEncardCond.PrimeCharPCond_36 → AlgInfinitePlaceCond_3
/-- 规定条件 AlgMvPolyCond_3。 -/ def ArithSubmodMatrixCond_12 : Prop := PairComm → NumFieldIsGaloisCond_49 → PrimePadicValNatCond → NumFieldOverCond_4 → AlgMvPolyCond_3
/-- 规定条件 AlgMvPolyCond_5。 -/ def ArithSubmodMatrixCond_11 : Prop := PairComm → NumFieldIsGaloisCond_45 → AlgMvPolyCond_5
/-- 规定 SubmodSubmodCond_6 的适用条件。 -/ def ArithSubmodMatrixCond_24 : Prop := MonicCond → AlgInfinitePlaceCond_3 → AlgMvPolyCond_3 → AlgMvPolyCond_5 → IntermediateFieldAdjoinCond_8 → MvPolyCond_29 → Arithmetic.submoduleMatrix.Core.SubmodSubmodCond_6
end Arithmetic.submoduleMatrix.Loc
end
end

/- P.M04371 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.Loc.ArithCond_263
open Polynomial APF.PPM.WCP Arithmetic.V.UniformlyEncardCond
section genAux
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
/-- 归纳得 s ^ e ∈ submodAux_17 p K n x (e * d)。 -/ theorem comapLinMap (hSLImpl : PrimeCharPCond_2) {x : η → WittVector p S} {s : S} {d : ℝ} (h : s ∈ submodAux_17 p K n x d) (e : ℕ) :
    s ^ e ∈ submodAux_17 p K n x (e * d) := by
  induction e with
  | zero => simpa using (hSLImpl p K n η S x).2.1
  | succ e ih => simpa [pow_succ, add_mul] using (hSLImpl p K n η S x).2.2.1 _ _ _ _ ih h
/-- 归纳得 ∏ v ∈ s, f v 属于右端集合。 -/ theorem prodDep2 (hSLImpl : PrimeCharPCond_2) {x : η → WittVector p S} {V : Type} (s : Finset V) (f : V → S) (d : V → ℝ)
    (h : ∀ v ∈ s, f v ∈ submodAux_17 p K n x (d v)) : ∏ v ∈ s, f v ∈ submodAux_17 p K n x (∑ v ∈ s, d v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hSLImpl p K n η S x).2.1
  | insert v s hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact (hSLImpl p K n η S x).2.2.1 _ _ _ _ (h v (Finset.mem_insert_self v s))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
/-- 证明 s ∈ submodAux_17 p K n x d'。 -/ theorem sMemSubmod (hSLImpl : PrimeCharPCond_2) {x : η → WittVector p S} {s : S} {d d' : ℝ} (h : s ∈ submodAux_17 p K n x d)
    (hd : d ≤ d') : s ∈ submodAux_17 p K n x d' := (hSLImpl p K n η S x).1 hd h
/-- 证明各维特分量所需的子模条件。 -/ theorem gcongrAux (hSLImpl : PrimeCharPCond_2) {x : η → WittVector p S} {c c' : ℝ} {a : WittVector p S}
    (h : OfEquivEquivCond p K n x c a) (hc : c ≤ c') : OfEquivEquivCond p K n x c' a := fun j hj =>
  sMemSubmod hSLImpl (h j hj) (by gcongr)
/-- 由单调性得各维特分量所需的子模条件。 -/ theorem wittVector_12 (hSLImpl : PrimeCharPCond_2) (x : η → WittVector p S) (c : ℕ) : OfEquivEquivCond p K n x c 0 :=
  gcongrAux hSLImpl (by simpa using (hSLImpl p K n η S x).2.2.2.2.1 0) (Nat.cast_nonneg c)
/-- 归纳得有限和满足 OfEquivEquivCond 条件。 -/ theorem sumMembership_4 (hSLImpl : PrimeCharPCond_2) (x : η → WittVector p S) (c : ℕ) {V : Type} (s : Finset V)
    (f : V → WittVector p S) (h : ∀ v ∈ s, OfEquivEquivCond p K n x c (f v)) : OfEquivEquivCond p K n x c (∑ v ∈ s, f v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittVector_12 hSLImpl x c
  | insert v s hvAux ih =>
    rw [Finset.sum_insert hvAux]
    exact ((hSLImpl p K n η S x).2.2.2.2.2.1 c _ _ (h v (Finset.mem_insert_self v s))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).1
/-- 归纳得各维特分量所需的子模条件。 -/ theorem wittVectorSucc (hSLImpl : PrimeCharPCond_2) (x : η → WittVector p S) {c : ℕ} {a : WittVector p S}
    (h : OfEquivEquivCond p K n x c a) (e : ℕ) : OfEquivEquivCond p K n x (e * c : ℕ) (a ^ e) := by
  induction e with
  | zero => simpa using (hSLImpl p K n η S x).2.2.2.2.1 1
  | succ e ih => simpa [pow_succ, add_mul] using (hSLImpl p K n η S x).2.2.2.2.2.2.1 _ _ _ _ ih h
/-- 证明各维特分量所需的子模条件。 -/ theorem evalAux_3 (hSLImpl : PrimeCharPCond_2) (x : η → WittVector p S) {c c₁ G : ℕ} (P : (WittVector p S)[X])
    (hP : P.natDegree ≤ G) (hc : ∀ k, OfEquivEquivCond p K n x c (P.coeff k)) {θ : WittVector p S}
    (hθ : OfEquivEquivCond p K n x c₁ θ) : OfEquivEquivCond p K n x (c + G * c₁ : ℕ) (P.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  refine sumMembership_4 hSLImpl x _ _ _ fun k hk => ?_
  have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  exact gcongrAux hSLImpl ((hSLImpl p K n η S x).2.2.2.2.2.2.1 _ _ _ _ (hc k) (wittVectorSucc hSLImpl x hθ k))
    (by push_cast; gcongr)
omit [CharP K p] in
/-- 证明各维特分量所需的子模条件。 -/ theorem wittVectorTeichmuller_8 {x : η → WittVector p S} {c : ℝ} {a : WittVector p S}
    (h : OfEquivEquivCond p K n x c a) : OfEquivEquivCond p K n x c (WittVector.teichmuller p (a.coeff 0)) := fun j hj => by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simpa using h 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hj0]; exact Submodule.zero_mem _
end genAux
section idealAux_16
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S]
omit [Fact p.Prime] in
/-- 给出 ev K dep F (MvPolynomial.monomial m c) 的等价表达式。 -/ theorem depEqSupport (F : Pt p ι S) (m : ProjH dep) (c : K) :
    ev K dep F (MvPolynomial.monomial m c) = c • ∏ v ∈ m.support, (F v.1.1).coeff v.1.2 ^ m v := by
  rw [ev, MvPolynomial.aeval_monomial, Algebra.smul_def, Finsupp.prod]
omit [Fact p.Prime] in
/-- 给出 idlEqP p ω m 的等价表达式。 -/ theorem supp6 (ω : ι → ℝ) (m : ProjH dep) :
    idlEqP p ω m = ∑ v ∈ m.support, (m v : ℝ) * (ω v.1.1 * natBd p v) := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
end idealAux_16
section clear
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}
/-- 证明给定的归属条件。 -/ theorem elimMemAdd (hSLImpl : PrimeCharPCond_2) (hCIImpl : PrimeCharPCond_41) {ι η ζ S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (x : ι → WittVector p S) (v u : S) (hvu : v * u = 1) (hvAux : OfEquivEquivCond p K n x 1 (WittVector.teichmuller p v))
    (Y : η → WittVector p S) (hY : ∀ j, OfEquivEquivCond p K n x 1 (Y j)) (Z : ζ → WittVector p S) (c : ℕ)
    (hZImpl : ∀ i, OfEquivEquivCond p K n (fun o : Option ι => o.elim (WittVector.teichmuller p u) x) c (Z i))
    (R : psIdl K fun _ : η ⊕ ζ => n) (k infPlace : ℕ) (hk : R ∈ smDep p _ K 1 k) (hκ : R ∈ smDep p _ K (Sum.elim 0 1) infPlace) :
    v ^ (c * infPlace * p ^ (n - 1)) * ev K _ (Sum.elim Y Z) R ∈ submodAux_17 p K n x (k + 2 * (c * infPlace) : ℕ) := by
  classical
  rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [depEqSupport, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun w => w.1.1.isLeft)]
  have hL : ∏ w ∈ m.support with w.1.1.isLeft, (Sum.elim Y Z w.1.1).coeff w.1.2 ^ m w ∈
      submodAux_17 p K n x (∑ w ∈ m.support with w.1.1.isLeft, (m w : ℝ) * natBd p w) := by
    refine prodDep2 hSLImpl _ _ _ fun w hw => ?_
    rcases w with ⟨⟨j | i, l⟩, hl⟩
    · exact comapLinMap hSLImpl (by simpa [natBd] using hY j l hl) _
    · cases (Finset.mem_filter.1 hw).2
  have hR : ∏ w ∈ m.support with ¬ w.1.1.isLeft, (Sum.elim Y Z w.1.1).coeff w.1.2 ^ m w ∈
      submodAux_17 p K n (fun o : Option ι => o.elim (WittVector.teichmuller p u) x)
        (∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * (c * natBd p w)) := by
    refine prodDep2 hSLImpl _ _ _ fun w hw => ?_
    rcases w with ⟨⟨j | i, l⟩, hl⟩
    · exact ((Finset.mem_filter.1 hw).2 rfl).elim
    · exact comapLinMap hSLImpl (by simpa [natBd, mul_div_assoc] using hZImpl i l hl) _
  have hsum := depIffSupp.1 hk m hm
  have hEp_3 := depIffSupp.1 hκ m hm
  rw [supp6, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft)] at hsum
  rw [supp6, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft)] at hEp_3
  have e1 : ∑ w ∈ m.support with w.1.1.isLeft, (m w : ℝ) * (Sum.elim (0 : η → ℝ) 1 w.1.1 * natBd p w) = 0 :=
    Finset.sum_eq_zero fun w hw => by
      rcases w with ⟨⟨j | i, l⟩, hl⟩
      · simp
      · cases (Finset.mem_filter.1 hw).2
  have e2 : ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * (Sum.elim (0 : η → ℝ) 1 w.1.1 * natBd p w) =
      ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * natBd p w :=
    Finset.sum_congr rfl fun w hw => by
      rcases w with ⟨⟨j | i, l⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw).2 rfl).elim
      · simp
  simp only [Pi.one_apply, one_mul] at hsum
  rw [e1, e2, zero_add] at hEp_3
  have hnn : 0 ≤ ∑ w ∈ m.support with ¬ w.1.1.isLeft, (m w : ℝ) * natBd p w :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (valPos16 w).le
  have hR' := hCIImpl p K n ι S x v u 1 (c * infPlace) hn hvu (by simpa using hvAux) _ (sMemSubmod hSLImpl hR (by
    simp only [mul_left_comm _ (c : ℝ), ← Finset.mul_sum]; push_cast; gcongr))
  have hmul := (hSLImpl p K n ι S x).2.2.1 _ _ _ _ hL hR'
  refine sMemSubmod hSLImpl (by rw [mul_left_comm]; exact hmul) ?_
  push_cast; linarith
end clear
section trace
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {Ω : Type} [Field Ω] [Algebra K Ω]
  {η' J A : Type} [Fintype J] [Fintype A] [DecidableEq J]
/-- 用维特向量定义 finsuppMembership。 -/ def finsuppMembership (r : η' → WittVector p Ω) (t : J → A → Ω) : η' ⊕ J → WittVector p (A → Ω) :=
  Sum.elim (fun l => WittVector.map (Pi.constRingHom A Ω) (r l)) fun j => WittVector.teichmuller p (t j)
/-- 给出 natBd p w 的等价表达式。 -/ theorem inrEq_5 (hn : 0 < n) {ι : Type} (w : inrE fun _ : ι => n) : natBd p w = (p : ℝ) ^ w.1.2 / (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [natBd, Nat.add_sub_cancel, pow_succ]
  field_simp
/-- 证明左端属于 submodAux_17 p K n r (2 * D + 1 : ℕ)。 -/ theorem traceMembership (hSLImpl : PrimeCharPCond_2) (hTB : SubmodMonotoneCond) [CharP K p] (hn : 0 < n) (r : η' → WittVector p Ω)
    (t : J → A → Ω) (e : A → Ω) (j₀ : J) (ht : ∀ a, t j₀ a = 1)
    (hchar : ∀ j k, (∏ a, (X - C (e a * t j a))).coeff k ∈ submodAux_17 p K n r (1 / (p : ℝ) ^ (n - 1)))
    (htrAux : ∀ μ : J → ℕ, (∀ j, μ j < Fintype.card A) →
      ∑ a, ∏ j, (e a * t j a) ^ μ j ∈ submodAux_17 p K n r (1 / (p : ℝ) ^ (n - 1)))
    (Q : psIdl K fun _ : η' ⊕ J => n) (D : ℕ) (hQ : Q ∈ smDep p _ K 1 D) :
    ∑ a, e a ^ (p ^ (n - 1) * D) * ev K _ (finsuppMembership r t) Q a ∈ submodAux_17 p K n r (2 * D + 1 : ℕ) := by
  classical
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hι : (1 : ℝ) ≤ (p : ℝ) ^ (n - 1) := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hAlgebraMapNeRoot : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by linarith
  set N := p ^ (n - 1) * D with hN
  let FAux : ℕ → Submodule K Ω := fun d => submodAux_17 p K n r (d / (p : ℝ) ^ (n - 1))
  have hMatrixBound_2 : Monotone FAux := fun a b h => (hSLImpl p K n η' Ω r).1 (by gcongr)
  have hB1 : (1 : Ω) ∈ FAux 0 := by simpa [FAux] using (hSLImpl p K n η' Ω r).2.1
  have hAddEqSubmod_2 : ∀ a b, FAux a * FAux b ≤ FAux (a + b) := fun a b => Submodule.mul_le.2 fun y hy z hz => by
    simpa [FAux, add_div] using (hSLImpl p K n η' Ω r).2.2.1 _ _ y z hy hz
  rw [Q.as_sum, map_sum]
  simp_rw [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hdegAux := depIffSupp.1 hQ m hm
  simp_rw [depEqSupport, Pi.smul_apply, Finset.prod_apply, Pi.pow_apply, mul_smul_comm, ← Finset.smul_sum]
  refine Submodule.smul_mem _ _ ?_
  by_cases hz : ∃ w ∈ m.support, w.1.1.isRight ∧ w.1.2 ≠ 0
  · obtain ⟨⟨⟨l | j, lv⟩, hl⟩, hw, h1, h2⟩ := hz
    · cases h1
    have h0 : ∀ a, ((finsuppMembership r t (Sum.inr j)).coeff lv a) ^ m ⟨(Sum.inr j, lv), hl⟩ = 0 := fun a => by
      simp [finsuppMembership, WittVector.teichmuller_coeff_pos p _ lv (Nat.pos_of_ne_zero h2),
        zero_pow (Finsupp.mem_support_iff.1 hw)]
    rw [Finset.sum_eq_zero fun a _ => by rw [Finset.prod_eq_zero hw (h0 a), mul_zero]]
    exact Submodule.zero_mem _
  push Not at hz
  set linearMapFstAdd := m.support.filter fun w => w.1.1.isLeft
  set mat54 := m.support.filter fun w => ¬ w.1.1.isLeft
  let g : (inrE fun _ : η' ⊕ J => n) → J := fun w => w.1.1.elim (fun _ => j₀) id
  let μ₀ : J → ℕ := fun j => ∑ w ∈ mat54 with g w = j, m w
  let cardFac : ℕ := ∑ w ∈ linearMapFstAdd, m w * p ^ w.1.2
  let B : Ω := ∏ w ∈ linearMapFstAdd, (w.1.1.elim (fun l => (r l).coeff w.1.2) fun _ => 0) ^ m w
  have hμ₀ : ∑ j, μ₀ j = ∑ w ∈ mat54, m w := Finset.sum_fiberwise mat54 g _
  have coeffAux_54 : ((cardFac + ∑ j, μ₀ j : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ D := by
    refine le_trans (le_of_eq ?_) hdegAux
    rw [supp6, ← Finset.sum_filter_add_sum_filter_not m.support (fun w => w.1.1.isLeft), hμ₀]
    simp only [cardFac, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [Pi.one_apply, one_mul, inrEq_5 hn]; ring
    · refine Finset.sum_congr rfl fun w hw => ?_
      rw [Pi.one_apply, one_mul, inrEq_5 hn]
      rcases w with ⟨⟨l | j, lv⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw).2 rfl).elim
      · rw [hz _ (Finset.mem_filter.1 hw).1 rfl]; simp [div_eq_mul_inv]
  have hkN : cardFac + ∑ j, μ₀ j ≤ N := by
    have := (div_le_iff₀ hAlgebraMapNeRoot).1 coeffAux_54
    rw [hN]; exact_mod_cast (by linarith : ((cardFac + ∑ j, μ₀ j : ℕ) : ℝ) ≤ (p : ℝ) ^ (n - 1) * D)
  let μ : J → ℕ := fun j => μ₀ j + if j = j₀ then N - ∑ j, μ₀ j else 0
  have hμ : ∑ j, μ j = N := by
    simp only [μ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega
  have hB : B ∈ FAux cardFac := by
    have := prodDep2 (K := K) (n := n) hSLImpl (x := r) linearMapFstAdd
      (fun w => (w.1.1.elim (fun l => (r l).coeff w.1.2) fun _ => 0) ^ m w) (fun w => (m w : ℝ) * natBd p w) fun w hw => by
      rcases w with ⟨⟨l | j, lv⟩, hl⟩
      · have h := (hSLImpl p K n η' Ω r).2.2.2.1 l lv hl
        rw [one_mul] at h
        exact comapLinMap hSLImpl h _
      · cases (Finset.mem_filter.1 hw).2
    refine sMemSubmod hSLImpl this (le_of_eq ?_)
    simp only [cardFac, inrEq_5 hn]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by ring
  have key := hTB K Ω FAux J A (fun j a => e a * t j a) hMatrixBound_2 hB1 hAddEqSubmod_2
    (fun j k => by simpa [FAux] using hchar j k) (fun μ hμ => by simpa [FAux] using htrAux μ hμ) B cardFac μ hB
  rw [hμ] at key
  have hsum : ∑ a, e a ^ N * ∏ w ∈ m.support, (finsuppMembership r t w.1.1).coeff w.1.2 a ^ m w =
      ∑ a, B * ∏ j, (e a * t j a) ^ μ j := Finset.sum_congr rfl fun a _ => by
    rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun w => w.1.1.isLeft)]
    have hL : ∏ w ∈ linearMapFstAdd, ((finsuppMembership r t w.1.1).coeff w.1.2 a) ^ m w = B :=
      Finset.prod_congr rfl fun w hw => by
        rcases w with ⟨⟨l | j, lv⟩, hl⟩
        · simp [finsuppMembership, WittVector.map_coeff]
        · cases (Finset.mem_filter.1 hw).2
    have hR : ∏ w ∈ mat54, ((finsuppMembership r t w.1.1).coeff w.1.2 a) ^ m w = ∏ j, t j a ^ μ₀ j := by
      rw [← Finset.prod_fiberwise mat54 g]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun w hw => ?_
      obtain ⟨hw1, hw2Aux⟩ := Finset.mem_filter.1 hw
      rcases w with ⟨⟨l | j', lv⟩, hl⟩
      · exact ((Finset.mem_filter.1 hw1).2 rfl).elim
      · obtain rfl : lv = 0 := hz _ (Finset.mem_filter.1 hw1).1 rfl
        obtain rfl : j' = j := hw2Aux
        simp [finsuppMembership]
    rw [hL, hR]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hμ]
    rw [mul_left_comm]
    congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = j₀
    · subst hj; simp [ht]
    · simp [μ, hj]
  rw [hsum]
  refine sMemSubmod hSLImpl key ?_
  rw [div_le_iff₀ hAlgebraMapNeRoot]
  have h1 : ((cardFac : ℕ) : ℝ) ≤ N := by exact_mod_cast le_trans (Nat.le_add_right _ _) hkN
  have h2 : (N : ℝ) = (p : ℝ) ^ (n - 1) * D := by rw [hN]; push_cast; ring
  push_cast
  nlinarith
end trace
section clusterAux
variable {p : ℕ} [Fact p.Prime] {Ω A : Type} [CommRing Ω]
/-- 用系数定义 wittVector_11。 -/ def wittVector_11 (w : A → WittVector p Ω) : WittVector p (A → Ω) := WittVector.mk p fun j a => (w a).coeff j
/-- 用维特向量映射定义 proj。 -/ def proj (a : A) : WittVector p (A → Ω) →+* WittVector p Ω := WittVector.map (Pi.evalRingHom (fun _ : A => Ω) a)
/-- 由外延性得 proj a (wittVector_11 w) = w a。 -/ theorem projEq_12 (w : A → WittVector p Ω) (a : A) : proj a (wittVector_11 w) = w a := by
  ext j; simp [proj, wittVector_11, WittVector.map_coeff]
/-- 化简左端为 RingHom.id _。 -/ theorem projAux_4 (a : A) : (proj (p := p) a).comp (WittVector.map (Pi.constRingHom A Ω)) = RingHom.id _ :=
  RingHom.ext fun w => by ext j; simp [proj, WittVector.map_coeff]
/-- 给出 proj a (WittVector.teichmuller p f) 的等价表达式。 -/ theorem projEqWittVector (a : A) (f : A → Ω) : proj a (WittVector.teichmuller p f) = WittVector.teichmuller p (f a) :=
  WittVector.map_teichmuller _ _ _
/-- 证明 w.coeff j a = (proj a w).coeff j。 -/ theorem coeffEqProj (w : WittVector p (A → Ω)) (j : ℕ) (a : A) : w.coeff j a = (proj a w).coeff j := by
  simp [proj, WittVector.map_coeff]
/-- 证明 w = w'。 -/ theorem wEq_3 {w w' : WittVector p (A → Ω)} (h : ∀ a, proj a w = proj a w') : w = w' :=
  WittVector.ext fun j => funext fun a => by rw [coeffEqProj, coeffEqProj, h]
/-- 化简左端为 P.eval (proj a w)。 -/ theorem projEqEval (a : A) (P : (WittVector p Ω)[X]) (w : WittVector p (A → Ω)) :
    proj a ((P.map (WittVector.map (Pi.constRingHom A Ω))).eval w) = P.eval (proj a w) := by
  rw [← eval_map_apply, Polynomial.map_map, projAux_4, Polynomial.map_id]
/-- 给出 ev K dep F Q a 的等价表达式。 -/ theorem dep2 {K : Type} [Field K] [Algebra K Ω] {ι : Type} {dep : ι → ℕ} (F : Pt p ι (A → Ω)) (Q : psIdl K dep)
    (a : A) : ev K dep F Q a = ev K dep (fun l => proj a (F l)) Q := by
  have : (Pi.evalAlgHom K (fun _ : A => Ω) a).comp (ev K dep F) = ev K dep (fun l => proj a (F l)) :=
    MvPolynomial.algHom_ext fun v => by simp [ev, coeffEqProj]
  exact DFunLike.congr_fun this Q
end clusterAux
/-- 证明 (w ^ m).coeff 0 = w.coeff 0 ^ m。 -/ theorem coeffEq_4 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (w : WittVector p R) (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := map_pow WittVector.constantCoeff w m
/-- 证明 w.coeff 0 属于右端集合。 -/ theorem coeffMemPow_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
    (hn : 0 < n) {x : η → WittVector p S} {w : WittVector p S} (h : OfEquivEquivCond p K n x 1 w) :
    w.coeff 0 ∈ submodAux_17 p K n x (1 / (p : ℝ) ^ (n - 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have := h 0 hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (1 : ℝ) * p ^ (0 + 1) / p ^ (m + 1) = 1 / p ^ (m + 1 - 1) := by
    rw [Nat.add_sub_cancel, pow_succ]; field_simp; ring
  rw [e] at this; exact this
/-- 化简左端为 1。 -/ theorem powEqOne_16 {p : ℕ} [Fact p.Prime] (n : ℕ) : ((p ^ (n - 1) : ℕ) : ℝ) * (1 / (p : ℝ) ^ (n - 1)) = 1 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  push_cast; field_simp
/-- 以 Fintype.card ι 作为多项式次数的上界。 -/ theorem univLeCard4 {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (θ a : ι → R) :
    (∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (θ σ'))).natDegree ≤ Fintype.card ι :=
  natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans <| (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun _ _ => natDegree_X_sub_C_le _).trans <| by
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_erase_le).trans (Finset.card_univ (α := ι)).le
/-- 估计 (∏ σ, (X - C (θ σ))).natDegree 的上界。 -/ theorem natDegreeLeCard_2 {R ι : Type} [CommRing R] [Fintype ι] (θ : ι → R) :
    (∏ σ, (X - C (θ σ))).natDegree ≤ Fintype.card ι :=
  (natDegree_prod_le _ _).trans <| (Finset.sum_le_sum fun _ _ => natDegree_X_sub_C_le _).trans <| by simp
end Arithmetic.submoduleMatrix.Loc.ArithCond_263
namespace Arithmetic.submoduleMatrix.Loc
open Polynomial APF.PPM.WCP Arithmetic.V.UniformlyEncardCond Arithmetic.submoduleMatrix.Loc.ArithCond_263
/-- 证明条件 ArithCond_263。 -/ theorem charPCharPOfInjectiveAlge : ArithCond_263 := by
  intro hSLImpl hIdealEqSMon hCIImpl epAux_4 hTB δ n
  obtain ⟨c₁, hc₁⟩ := hIdealEqSMon δ 2 n
  obtain ⟨c₂, hc₂⟩ := hIdealEqSMon 1 (3 + δ * c₁) n
  refine ⟨c₂ + 1, ?_⟩
  intro p _ K Ω _ _ _ _ infPlace k η ζ A η' E _ _ _ _ _ _ T r c₀ R hn hE ep3 hvp idealSpan_48 aevalCoeff_5 hTrdegEqBy_2 hc₀
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set q := p ^ (n - 1) with hq
  set coeffAux_68 := T.vp.coeff 0 with hCoeffDistinct_4
  set k₂ := k2A (c₂ + 1) infPlace k with hk₂
  let st : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → WittVector p Ω := fun j a =>
    j.elim ![1, T.vp, T.aLePow a] (Sum.elim (T.y · a) fun v => ![T.polyMvP v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)
  let t : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → Ω := fun j a => (st j a).coeff 0
  let x := finsuppMembership r t
  let u : A → Ω := fun _ => coeffAux_68⁻¹
  let x' : Option (η' ⊕ (Fin 3 ⊕ η ⊕ Fin 3 × ζ)) → WittVector p (A → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u) x
  have hx : ∀ l, OfEquivEquivCond p K n x 1 (x l) := (hSLImpl p K n _ _ x).2.2.2.1
  have hx' : ∀ o, OfEquivEquivCond p K n x' 1 (x' o) := (hSLImpl p K n _ _ x').2.2.2.1
  have hmul' : ∀ (c c' : ℕ) a b, OfEquivEquivCond p K n x' c a → OfEquivEquivCond p K n x' c' b →
      OfEquivEquivCond p K n x' (c + c' : ℕ) (a * b) := (hSLImpl p K n _ _ x').2.2.2.2.2.2.1
  have hconst : ∀ l, OfEquivEquivCond p K n x' (1 : ℕ) (WittVector.map (Pi.constRingHom A Ω) (r l)) := fun l => by
    rw [Nat.cast_one]; exact hx' (some (.inl l))
  have hWittVectorEq_3 : ∀ j, OfEquivEquivCond p K n x' (1 : ℕ) (WittVector.teichmuller p (t j)) := fun j => by
    rw [Nat.cast_one]; exact hx' (some (.inr j))
  have hu : OfEquivEquivCond p K n x' (1 : ℕ) (WittVector.teichmuller p u) := by rw [Nat.cast_one]; exact hx' none
  have hinv : ∀ j, OfEquivEquivCond p K n x' (2 : ℕ) (WittVector.teichmuller p fun a => t j a * coeffAux_68⁻¹) := fun j => by
    have := hmul' 1 1 _ _ (hWittVectorEq_3 j) hu
    rw [← map_mul] at this
    exact this
  let Θ : ζ → WittVector p (A → Ω) := fun i => wittVector_11 fun a => T.polyMvP i (T.s i a)
  have hProjEqProjEq : ∀ i a, proj a (Θ i) = T.polyMvP i (T.s i a) := fun i a => projEq_12 _ a
  have hderAux : ∀ i τ, (derivative (∏ σ, (X - C (T.polyMvP i σ)))).eval (T.polyMvP i τ) = T.g' i τ := fun i τ => by
    have := epAux_4 _ _ (T.polyMvP i) 1 τ
    simp only [Pi.one_apply, map_one, one_mul] at this
    rw [derivative_prod_finset, MatrixAux.g', ← this]
    simp
  have hΘ : ∀ i, OfEquivEquivCond p K n x' c₁ (Θ i) := fun i => by
    refine hc₁ p K _ (A → Ω) x' ((∏ σ, (X - C (T.polyMvP i σ))).map (WittVector.map (Pi.constRingHom A Ω))) (Θ i)
      (fun a => t (.inr (.inr (1, i))) a * coeffAux_68⁻¹) ?_ ?_ ?_ ?_ ?_ ?_
    · exact natDegree_map_le.trans ((natDegreeLeCard_2 _).trans (hE i))
    · intro m
      obtain ⟨l, hl⟩ := idealSpan_48 (Or.inr (Or.inl ⟨i, m, Or.inl rfl⟩))
      rw [coeff_map, ← hl]
      exact gcongrAux hSLImpl (hconst l) (by norm_num)
    · refine wEq_3 fun a => ?_
      rw [projEqEval, map_zero, hProjEqProjEq, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (T.s i a)) (by simp)
    · funext a
      have h := congrArg (fun w => w.coeff 0) (ep3.1 i a).1
      simp only [WittVector.mul_coeff_zero] at h
      rw [Pi.mul_apply, Pi.one_apply, coeffEqProj, derivative_map, projEqEval, hProjEqProjEq, hderAux]
      show (T.ia i a).coeff 0 * coeffAux_68⁻¹ * (T.g' i (T.s i a)).coeff 0 = 1
      rw [mul_right_comm, h, mul_inv_cancel₀ hvp]
    · exact gcongrAux hSLImpl (hWittVectorEq_3 (.inr (.inr (0, i)))) (by norm_num)
    · exact hinv _
  let wittVector_123 : ∀ i, (E i → WittVector p Ω) → (WittVector p (A → Ω))[X] :=
    fun i b => (T.zeroNeEval i b).map (WittVector.map (Pi.constRingHom A Ω))
  let L' : ζ → WittVector p (A → Ω) := fun i => (wittVector_123 i (T.ep' i)).eval (Θ i)
  let L : ζ → WittVector p (A → Ω) := fun i => (wittVector_123 i (T.ep' i * T.z i)).eval (Θ i)
  let Z : ζ → WittVector p (A → Ω) := fun i => wittVector_11 fun a => T.z i (T.s i a)
  have realAux_45 : ∀ i a, proj a (Z i) = T.z i (T.s i a) := fun i a => projEq_12 _ a
  have hProjEqEp : ∀ i a, proj a (L' i) = T.ep' i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [projEqEval, hProjEqProjEq]; exact epAux_4 _ _ (T.polyMvP i) (T.ep' i) (T.s i a)
  have hpL : ∀ i a, proj a (L i) = T.ep' i (T.s i a) * T.z i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [projEqEval, hProjEqProjEq]; exact epAux_4 _ _ (T.polyMvP i) (T.ep' i * T.z i) (T.s i a)
  have hL' : ∀ i, OfEquivEquivCond p K n x' (1 + δ * c₁ : ℕ) (L' i) := fun i =>
    evalAux_3 hSLImpl x' _ (natDegree_map_le.trans ((univLeCard4 _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := idealSpan_48 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inl rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hL : ∀ i, OfEquivEquivCond p K n x' (1 + δ * c₁ : ℕ) (L i) := fun i =>
    evalAux_3 hSLImpl x' _ (natDegree_map_le.trans ((univLeCard4 _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := idealSpan_48 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inr rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hZImpl : ∀ i, OfEquivEquivCond p K n x' c₂ (Z i) := fun i => by
    have hb : ∀ a, (T.ib i a).coeff 0 * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = coeffAux_68 := by
      intro a
      have h := congrArg (fun w => w.coeff 0) (ep3.1 i a).2
      simpa only [WittVector.mul_coeff_zero] using h
    refine hc₂ p K _ (A → Ω) x' (C (L' i) * X + C (-L i)) (Z i)
      (fun a => t (.inr (.inr (2, i))) a * coeffAux_68⁻¹) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [add_zero]; exact gcongrAux hSLImpl (hL' i) (by push_cast; linarith)
      · rw [zero_add]
        exact gcongrAux hSLImpl (((hSLImpl p K n _ _ x').2.2.2.2.2.1 _ _ _ (hL i) (hL i)).2) (by push_cast; linarith)
      · rw [add_zero]; exact gcongrAux hSLImpl (wittVector_12 hSLImpl x' 0) (by push_cast; positivity)
    · refine wEq_3 fun a => ?_
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_neg, map_add, map_mul, map_neg, map_zero, hProjEqEp, hpL, realAux_45]
      ring
    · funext a
      simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [Pi.mul_apply, Pi.one_apply, coeffEqProj, hProjEqEp, WittVector.mul_coeff_zero]
      show (T.ib i a).coeff 0 * coeffAux_68⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = 1
      rw [mul_right_comm, hb, mul_inv_cancel₀ hvp]
    · have he : (Z i).coeff 0 = (fun a => t (.inr (.inr (2, i))) a * coeffAux_68⁻¹) * (L i).coeff 0 := by
        funext a
        rw [Pi.mul_apply, coeffEqProj (L i), hpL, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero]
        show (T.z i (T.s i a)).coeff 0 = (T.ib i a).coeff 0 * coeffAux_68⁻¹ *
          ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)
        rw [show (T.ib i a).coeff 0 * coeffAux_68⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 *
          (T.g' i (T.s i a)).coeff 0) = (T.z i (T.s i a)).coeff 0 * ((T.ib i a).coeff 0 *
          ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)) * coeffAux_68⁻¹ by ring, hb, mul_assoc,
          mul_inv_cancel₀ hvp, mul_one]
      rw [he, map_mul]
      exact gcongrAux hSLImpl (hmul' _ _ _ _ (hinv _) (wittVectorTeichmuller_8 (hL i))) (by push_cast; linarith)
    · exact gcongrAux hSLImpl (hinv _) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (δ * c₁)])
  let Y : η → WittVector p (A → Ω) := fun j => x (.inr (.inr (.inl j)))
  have hvAux : OfEquivEquivCond p K n x 1 (WittVector.teichmuller p fun _ : A => coeffAux_68) := hx (.inr (.inl 1))
  have hclear := elimMemAdd hSLImpl hCIImpl hn x (fun _ => coeffAux_68) u (funext fun _ => mul_inv_cancel₀ hvp) hvAux Y (fun j => hx _)
    Z c₂ hZImpl R k infPlace aevalCoeff_5 hTrdegEqBy_2
  have hLogBound_46 := comapLinMap hSLImpl (coeffMemPow_2 hn (hx (.inr (.inl 2)))) q
  have hvv := comapLinMap hSLImpl (coeffMemPow_2 hn hvAux) (infPlace * q)
  rw [powEqOne_16] at hLogBound_46
  rw [Nat.cast_mul, mul_assoc, powEqOne_16, mul_one] at hvv
  have hW := (hSLImpl p K n _ _ x).2.2.1 _ _ _ _ ((hSLImpl p K n _ _ x).2.2.1 _ _ _ _ hLogBound_46 hvv) hclear
  obtain ⟨RingExpCharExpCharTheory, hQW, hWeq⟩ := Submodule.mem_map.1 (sMemSubmod hSLImpl hW (show _ ≤ ((k₂ : ℕ) : ℝ) by
    simp only [hk₂, k2A]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) infPlace,
      Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) (c₂ * infPlace)]))
  have hWa : ∀ a, ev K _ x RingExpCharExpCharTheory a = (T.aLePow a).coeff 0 ^ q * coeffAux_68 ^ (infPlace * q) * (coeffAux_68 ^ (c₂ * infPlace * q) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) := by
    intro a
    have h := congrFun hWeq a
    rw [AlgHom.toLinearMap_apply] at h
    rw [h, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, dep2]
    congr 3
    refine congrArg _ (funext fun l => ?_)
    rcases l with j | i
    · simp [Y, x, finsuppMembership, projEqWittVector, t, st]
    · exact realAux_45 i a
  have htrace := traceMembership hSLImpl hTB hn r t (fun a => (T.epImpl a).coeff 0) (.inl 0)
    (fun a => WittVector.one_coeff_zero p Ω) (fun j m => by
      obtain ⟨l, hl⟩ := idealSpan_48 (Or.inr (Or.inr (Or.inl ⟨j, m, rfl⟩)))
      have hmapAux : (∏ a, (X - C (T.matrixAux_43 j a))).map WittVector.constantCoeff =
          ∏ a, (X - C ((T.epImpl a).coeff 0 * t j a)) := by
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Polynomial.map_sub, map_X, map_C]
        exact congrArg (fun c => X - C c) (WittVector.mul_coeff_zero _ _)
      rw [← hmapAux, coeff_map, ← hl]
      exact coeffMemPow_2 hn ((hSLImpl p K n _ _ r).2.2.2.1 l)) (fun μ hμ => by
      obtain ⟨l, hl⟩ := idealSpan_48 (Or.inr (Or.inr (Or.inr ⟨μ, hμ, rfl⟩)))
      have h : ∑ a, ∏ j, ((T.epImpl a).coeff 0 * t j a) ^ μ j =
          WittVector.constantCoeff (∑ a, ∏ j, T.matrixAux_43 j a ^ μ j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        exact congrArg (· ^ μ j) (WittVector.mul_coeff_zero _ _).symm
      rw [h, ← hl]
      exact coeffMemPow_2 hn ((hSLImpl p K n _ _ r).2.2.2.1 l)) RingExpCharExpCharTheory k₂ hQW
  obtain ⟨l₀, hl₀⟩ := idealSpan_48 (Or.inl rfl)
  have hValLeOne := comapLinMap hSLImpl (coeffMemPow_2 hn ((hSLImpl p K n _ _ r).2.2.2.1 l₀)) q
  rw [powEqOne_16, hl₀] at hValLeOne
  refine ⟨T.fldNorm.coeff 0 ^ q * ∑ a, (T.epImpl a).coeff 0 ^ (q * k₂) * ev K _ x RingExpCharExpCharTheory a,
    sMemSubmod hSLImpl ((hSLImpl p K n _ _ r).2.2.1 _ _ _ _ hValLeOne htrace) (by push_cast; linarith), ?_⟩
  have hbe : ∀ a, (T.be a).coeff 0 = (T.aLePow a).coeff 0 * T.β.coeff 0 * coeffAux_68 ^ ((c₂ + 1) * infPlace + 1) := fun a => by
    rw [← (ep3.2.1 a), WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeffEq_4]
  have hCoeffEq_32 : coeffAux_68 = T.fldNorm.coeff 0 * ∑ a, (T.epImpl a).coeff 0 ^ k₂ := by
    have h := congrArg WittVector.constantCoeff ep3.2.2
    simp only [map_mul, map_sum, map_pow] at h
    exact h.symm
  have key : ∀ a, c₀ = T.β.coeff 0 ^ q * coeffAux_68 ^ q * ev K _ x RingExpCharExpCharTheory a := fun a => by
    rw [hWa a, hc₀ a, hbe a]
    ring
  have isIntegralAux_184 : (∑ a, (T.epImpl a).coeff 0 ^ k₂) ^ q = ∑ a, (T.epImpl a).coeff 0 ^ (q * k₂) := by
    rw [hq, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun a _ => by rw [← pow_mul, mul_comm]
  apply mul_right_cancel₀ (pow_ne_zero q hvp)
  rw [show c₀ * coeffAux_68 ^ q = c₀ * (T.fldNorm.coeff 0 ^ q * ∑ a, (T.epImpl a).coeff 0 ^ (q * k₂)) by
    rw [hCoeffEq_32, mul_pow, isIntegralAux_184]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [key a]
  ring
end Arithmetic.submoduleMatrix.Loc
end
end

/- P.M83086 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.Loc
open Polynomial NumberField APF APF.PPM.WCP Arithmetic.submoduleMatrix.Core
/-- 要求存在满足所列约束的 R'。 -/ def AlgInfinitePlaceCond_2 (δ n isAdicIdeal2 : ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype η] [Fintype ζ] (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ) (infPlace k M N : ℕ)
    (f : Option φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ)
    (c : γ → ℤ) (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (ResGeo.PFC p) Ω]
    (x : Pt p (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ) Ω) (r : Pt p (Fin M) Ω) (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n)
    (R : psIdl (ResGeo.PFC p) fun _ : η ⊕ ζ => n),
    0 < n → 0 < 𝒜.W.natDegree → (∀ i, (𝒜.idealMvPolynomial (f.getD 𝒜.inf) i).natDegree ≤ δ) →
    IsDomIsUnit (mvPolyAux_151 𝒜 δ f) (isAdicIdeal2 * infPlace) (k2A isAdicIdeal2 infPlace k) D' N b → 𝒜.ValConj c →
    R ∈ smDep p _ _ 1 k → R ∈ smDep p _ _ (Sum.elim 0 1) infPlace → 𝒜.FpDual c p n (f.getD 𝒜.inf) Q₀ R →
    (polynomialAlgNumbers c x D').coeff 0 ≠ 0 → (∀ a, polynomialAlgNumbers c x D' ^ N * r a = polynomialAlgNumbers c x (b a)) →
    ∃ R' ∈ smDep p (fun _ : Fin M => n) (ResGeo.PFC p) 1 (2 * k2A isAdicIdeal2 infPlace k + 2 : ℕ),
      ev _ _ (fun l => x (.inl l)) Q₀ = (x (evalEqUniv f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R'
/-- 要求存在 A 等，使所列约束同时成立。 -/ def NumFieldIsGaloisCond_42 {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ] (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (g : φ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L),
    AlgNumFieldDegPadicValNatData 𝒜 δ k J c t L ϑ →
    ∃ (A : Type) (E : ζ → Type) (_ : Fintype A) (_ : ∀ i, Fintype (E i)) (_ : ∀ i, DecidableEq (E i))
      (S : (ptsEq 𝒜 g c t).InjNat (algebraMap ℚ L) A E) (a₀ : A) (V : ℕ),
      S.Θ a₀ = ϑ ∧ Fintype.card A ≤ δ ∧ (∀ i, Fintype.card (E i) ≤ δ) ∧ 0 < V ∧ Real.log V ≤ e * J ∧
      (∀ (w : PrA L) (q : ℕ), Over w q →
        let v : ℚ[X] → L → L := fun a x => aeval x a / ((ptsEq 𝒜 g c t).D : L)
        BddDegA S.Θ w q (padicValNat q V) ∧ (∀ i, BddDegA (S.ρ i) w q (padicValNat q V)) ∧
        (∀ a, WithTopCond w q (-(padicValNat q V : ℤ)) (v (ptsEq 𝒜 g c t).be (S.Θ a)) ∧
          ∀ j, WithTopCond w q (-(padicValNat q V : ℤ)) (v ((ptsEq 𝒜 g c t).y j) (S.Θ a))) ∧
        (∀ i σ, WithTopCond w q (-(padicValNat q V : ℤ)) (v ((ptsEq 𝒜 g c t).zzA i) (S.ρ i σ))) ∧
        w.valuation L ((q : L) ^ padicValNat q V) ≤ w.valuation L (v (ptsEq 𝒜 g c t).be (S.Θ a₀))) ∧
      ∀ τ : L →+* ℂ,
        let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / ((ptsEq 𝒜 g c t).D : L))‖
        (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp (e * J) ∧ v (ptsEq 𝒜 g c t).be (S.Θ a) ≤ Real.exp (e * J) ∧
          (∀ j, v ((ptsEq 𝒜 g c t).y j) (S.Θ a) ≤ Real.exp (e * J)) ∧
          ∀ a' ≠ a, Real.exp (-(e * J)) ≤ ‖τ (S.Θ a - S.Θ a')‖) ∧
        (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp (e * J) ∧ v ((ptsEq 𝒜 g c t).zzA i) (S.ρ i σ) ≤ Real.exp (e * J) ∧
          ∀ σ' ≠ σ, Real.exp (-(e * J)) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) ∧
        Real.exp (-(e * J)) ≤ v (ptsEq 𝒜 g c t).be (S.Θ a₀)
/-- 要求存在满足所列约束的 Y。 -/ def NumFieldIsGaloisCond_36 {γ σ ν η ζ φ : Type} (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ) (δ k k₁ : ℕ) {M : ℕ} (N : ℕ) (g : φ)
    (D' : MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (w : Nat.Primes → PrA L),
      AlgNumFieldDegPadicValNatData 𝒜 δ k J c t L ϑ → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
      (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.eisensteinSeriesUpperHalfPlane c t ϑ g i) ≤ 1) ∧
        (∀ i, (w q).valuation L (𝒜.toSubmodAux c t ϑ g i) ≤ 1) ∧
        (𝒜.multiplicityLeMul g = false → δ < (q : ℕ) ∧ ∀ i, ValSubringIdealCond (w q) (𝒜.nodeA c t ϑ g i))) →
      ∃ Y : Yv ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        (∀ q ∈ Ps, pMemIdeal (w q) q (𝒜.toSubmodAlg c t ϑ g) - 1 - ofRealEq_2 δ (𝒜.multiplicityLeMul g) * (k₁ + 1) ≤
          padicValRat q (Y (.inr (.inr 1)))) ∧
        ∀ t' : σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ → ℚ, t' ∘ toLexE = t → (∀ v, t' (evalEqUniv (some g) v) = Y v) →
          polynomialAlgNumbers c t' D' ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, 0 ≤ padicValRat q (polynomialAlgNumbers c t' (b a) / polynomialAlgNumbers c t' D' ^ N)
/-- 要求存在满足所列约束的 Y。 -/ def NumFieldIsGaloisCond_37 {γ σ ν η ζ φ : Type} (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) {M : ℕ} (N : ℕ)
    (D' : MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (τ : L →+* ℂ) (h : ℝ),
      AlgNumFieldDegPadicValNatData 𝒜 δ k J c t L ϑ → 0 ≤ h → (∀ i, ‖τ (𝒜.eisensteinSeriesUpperHalfPlane c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      (∀ i, ‖τ (𝒜.toSubmodAux c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      ∃ Y : Yv ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        |(Y (.inr (.inr 1)) : ℝ)| ≤ 2 * ‖τ (𝒜.toSubmodAlg c t ϑ 𝒜.inf)‖ ∧
        ∀ t' : σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ → ℚ, t' ∘ toLexE = t → (∀ v, t' (evalEqUniv none v) = Y v) →
          polynomialAlgNumbers c t' D' ≠ 0 ∧ ∀ a, |((polynomialAlgNumbers c t' (b a) / polynomialAlgNumbers c t' D' ^ N : ℚ) : ℝ)| ≤ Real.exp (e * (h + 1))
/-- 规定 NumFieldIsGaloisCond_42 的适用条件。 -/ def AlgCardCond (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ)
    (δ k G : ℕ) (g : φ), ArithCond_3.BddDegreeModelCond G 𝒜 →
    δ + k + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G → NumFieldIsGaloisCond_42 𝒜 δ k g (e G)
/-- 规定 NumFieldIsGaloisCond_36 的适用条件。 -/ def AlgMvPolyCond_2 (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N G : ℕ) (g : φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ), ArithCond_3.BddDegreeModelCond G 𝒜 →
    δ + k + k₁ + k₂ + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G →
    0 < k₂ → IsDomIsUnit (mvPolyAux_151 𝒜 δ (some g)) k₁ k₂ D' N b → NumFieldIsGaloisCond_36 𝒜 δ k k₁ N g D' b (e G)
/-- 规定 NumFieldIsGaloisCond_37 的适用条件。 -/ def AlgMvPolyCond_4 (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N G : ℕ) (D' : MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ), ArithCond_3.BddDegreeModelCond G 𝒜 →
    δ + k + k₁ + k₂ + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G →
    0 < k₂ → IsDomIsUnit (mvPolyAux_151 𝒜 δ none) k₁ k₂ D' N b → NumFieldIsGaloisCond_37 𝒜 δ k N D' b (e G)
/-- 规定所列各项次数条件。 -/ def MvPSr.BddDegA {ι η ζ : Type} (𝒞 : MvPSr (MvPolynomial ι ℤ) η ζ) (G : ℕ) : Prop :=
  (ArithCond_3.BddDegA G 𝒞.D ∧ ArithCond_3.BddDegA G 𝒞.vp ∧ ArithCond_3.BddDegA G 𝒞.β) ∧
    (ArithCond_3.NatDegreeBddDegreeCond G 𝒞.W ∧ ArithCond_3.NatDegreeBddDegreeCond G 𝒞.be ∧ ArithCond_3.NatDegreeBddDegreeCond G 𝒞.e) ∧ (∀ j, ArithCond_3.NatDegreeBddDegreeCond G (𝒞.y j)) ∧
    ∀ i, ArithCond_3.NatDegreeBddDegreeCond G (𝒞.polyMvP i) ∧ ArithCond_3.NatDegreeBddDegreeCond G (𝒞.idealMvPolynomial i) ∧ ArithCond_3.NatDegreeBddDegreeCond G (𝒞.zzA i) ∧
      ArithCond_3.NatDegreeBddDegreeCond G (𝒞.θ i) ∧ ArithCond_3.NatDegreeBddDegreeCond G (𝒞.e' i)
/-- 要求存在 D' 等，使所列约束同时成立。 -/ def MvPMonic (ce : ℕ → ℕ) : Prop :=
  ∀ (ι η ζ : Type) [Fintype η] [Fintype ζ] (𝒞 : MvPSr (MvPolynomial ι ℤ) η ζ) (k₁ k₂ G : ℕ), 𝒞.W.Monic →
    (∀ i, (𝒞.idealMvPolynomial i).Monic) → k₁ + k₂ + Fintype.card η + Fintype.card ζ ≤ G → 𝒞.BddDegA G →
    ∃ (D' : MvPolynomial ι ℤ) (M N : ℕ) (b : Fin M → MvPolynomial ι ℤ), IsDomIsUnit 𝒞 k₁ k₂ D' N b ∧ M ≤ ce G ∧ N ≤ ce G ∧
      ArithCond_3.BddDegA (ce G) D' ∧ ∀ a, ArithCond_3.BddDegA (ce G) (b a)
end Arithmetic.submoduleMatrix.Loc
end
end

/- P.M80097 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.Loc
open Polynomial APF APF.PPM.WCP Arithmetic.submoduleMatrix.Core
/-- 化简左端为 polynomialAlgNumbers c (x ∘ e)。 -/ theorem renameEq_13 {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (x : ι' → S) (e : ι → ι') :
    (polynomialAlgNumbers c x).comp (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) e)).toRingHom = polynomialAlgNumbers c (x ∘ e) := by
  refine RingHom.ext fun P => ?_
  show MvPolynomial.eval₂ _ _ (MvPolynomial.rename _ P) = MvPolynomial.eval₂ _ _ P
  rw [MvPolynomial.eval₂_rename, Sum.elim_comp_map]
  rfl
/-- 证明 w.coeff 0 非零。 -/ theorem coeffNeZero_2 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Nontrivial S]
    {w : WittVector p S} (hw : IsUnit w) : w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero
/-- 证明 (w.coeff 0) 可逆。 -/ theorem isUnitCoeff_3 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {w : WittVector p S} (hw : IsUnit w) :
    IsUnit (w.coeff 0) :=
  hw.map (WittVector.constantCoeff (p := p) (R := S))
/-- 化简左端为 x v。 -/ theorem mvPolyEq_303 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (v : ι) :
    polynomialAlgNumbers c x (MvPolynomial.X (Sum.inr v)) = x v := by
  show MvPolynomial.eval₂ _ _ (MvPolynomial.X _) = _
  rw [MvPolynomial.eval₂_X]
  rfl
/-- 证明条件 ArithCond_413。 -/ theorem arithmeticCond_154 : ArithCond_413 := by
  intro getDAux_3 epAux_5 δ n
  obtain ⟨isAdicIdeal2, hCNotMemAdjoin⟩ := getDAux_3 δ n
  refine ⟨isAdicIdeal2, ?_⟩
  intro γ σ ν η ζ φ _ _ 𝒜 infPlace k M N f D' b c p _ Ω _ _ _ x r Q₀ R hn hW mulRightAux hcert infinitePlaceHcert_2 hR1 hR2Impl hform hD' hr
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (ResGeo.PFC p) Ω).injective p
  set up := (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) (toLexE (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  set x' : σ ⊕ ν → WittVector p Ω := x ∘ toLexE
  have hcomp : (polynomialAlgNumbers c x).comp up = polynomialAlgNumbers c x' := renameEq_13 c x toLexE
  have aevalEqEvalEval : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (t : WittVector p Ω),
      (P.map up).eval₂ (polynomialAlgNumbers c x) t = sub4 c x' t P := by
    intro P t
    rw [eval₂_map, hcomp]
    rfl
  have smoothCurve_4 : (mvPolyAux_151 𝒜 δ f).W = 𝒜.W.map up := rfl
  have hGetDEq : ∀ i, (mvPolyAux_151 𝒜 δ f).idealMvPolynomial i = (𝒜.idealMvPolynomial (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hSubmodFrameEq : ∀ i, (mvPolyAux_151 𝒜 δ f).polyMvP i = (𝒜.polyMvP (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hGetDEq_2 : ∀ i, (mvPolyAux_151 𝒜 δ f).zzA i = (𝒜.zzA (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hboundAux : ∀ j, (mvPolyAux_151 𝒜 δ f).y j = (𝒜.y (f.getD 𝒜.inf) j).map up := fun _ => rfl
  have nthAux : (mvPolyAux_151 𝒜 δ f).be = (𝒜.be (f.getD 𝒜.inf)).map up := rfl
  have hDx : polynomialAlgNumbers c x (mvPolyAux_151 𝒜 δ f).D = polynomialAlgNumbers c x' 𝒜.D := by
    rw [← hcomp]
    rfl
  have hInrEq_9 : polynomialAlgNumbers c x (mvPolyAux_151 𝒜 δ f).β = x (evalEqUniv f (.inr (.inr 1))) := mvPolyEq_303 c x _
  have hunit : IsUnit (polynomialAlgNumbers c x D') := WittVector.isUnit_of_coeff_zero_ne_zero _ hD'
  obtain ⟨hValEqOne, hHcertWittVector_2, hHcertWittVector_3, hHcertWittVector⟩ := (hcert (WittVector p Ω) (polynomialAlgNumbers c x)).1 hunit
  have hIsUnitEq : IsUnit (polynomialAlgNumbers c x' 𝒜.D) := hDx ▸ hValEqOne
  have roots : ∀ P : (WittVector p Ω)[X], P.Monic → P.Separable →
      ∃ Θ : Fin P.natDegree → WittVector p Ω, P = ∏ i, (X - C (Θ i)) ∧ Function.Injective Θ := by
    intro P hP hs
    obtain ⟨Θ, h, hinj⟩ := epAux_5 p Ω P hP hs.map
    exact ⟨Θ, h, fun i j hij => hinj (congrArg (fun w : WittVector p Ω => w.coeff 0) hij)⟩
  have hMonicEqPoly_2 : ((mvPolyAux_151 𝒜 δ f).W.map (polynomialAlgNumbers c x)).Monic := by
    rw [smoothCurve_4]
    exact (𝒜.monic.1.map up).map _
  have hMonicEqBy_2 : ∀ i, (((mvPolyAux_151 𝒜 δ f).idealMvPolynomial i).map (polynomialAlgNumbers c x)).Monic := by
    intro i
    rw [hGetDEq]
    exact ((𝒜.monic.2 _ i).map up).map _
  obtain ⟨Θ, hΘ, hIsIntegralEq_15⟩ := roots _ hMonicEqPoly_2 hHcertWittVector_3
  choose ρ hρ integrableAux_22 using fun i => roots _ (hMonicEqBy_2 i) (hHcertWittVector i)
  have hNatDegreeEq_12 : ((mvPolyAux_151 𝒜 δ f).W.map (polynomialAlgNumbers c x)).natDegree = 𝒜.W.natDegree := by
    rw [smoothCurve_4, (𝒜.monic.1.map up).natDegree_map, 𝒜.monic.1.natDegree_map]
  have hNatDegreeEqGetD : ∀ i, (((mvPolyAux_151 𝒜 δ f).idealMvPolynomial i).map (polynomialAlgNumbers c x)).natDegree = (𝒜.idealMvPolynomial (f.getD 𝒜.inf) i).natDegree := by
    intro i
    rw [hGetDEq, ((𝒜.monic.2 _ i).map up).natDegree_map, (𝒜.monic.2 _ i).natDegree_map]
  have : Nonempty (Fin ((mvPolyAux_151 𝒜 δ f).W.map (polynomialAlgNumbers c x)).natDegree) := ⟨⟨0, by rw [hNatDegreeEq_12]; exact hW⟩⟩
  have hEp : ∀ a, sub4 c x' (Θ a) 𝒜.W = 0 := by
    intro a
    have h0 : ((mvPolyAux_151 𝒜 δ f).W.map (polynomialAlgNumbers c x)).eval (Θ a) = 0 := by
      rw [hΘ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    rw [eval_map, smoothCurve_4, aevalEqEvalEval] at h0
    exact h0
  have hs : ∀ i a, ∃ s, ((mvPolyAux_151 𝒜 δ f).polyMvP i).eval₂ (polynomialAlgNumbers c x) (Θ a) = ρ i s := by
    intro i a
    have h0 : (((mvPolyAux_151 𝒜 δ f).idealMvPolynomial i).map (polynomialAlgNumbers c x)).eval (((mvPolyAux_151 𝒜 δ f).polyMvP i).eval₂ (polynomialAlgNumbers c x) (Θ a)) = 0 := by
      rw [eval_map, hGetDEq, hSubmodFrameEq, aevalEqEvalEval, aevalEqEvalEval]
      exact (infinitePlaceHcert_2 (WittVector p Ω) x' (Θ a) hIsUnitEq (hEp a)).2 _ i
    rw [hρ i, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨s, -, hs⟩ := h0
    exact ⟨s, by simpa [sub_eq_zero] using hs⟩
  choose s hs using hs
  let S : (mvPolyAux_151 𝒜 δ f).InjNat (polynomialAlgNumbers c x) (Fin ((mvPolyAux_151 𝒜 δ f).W.map (polynomialAlgNumbers c x)).natDegree)
      (fun i => Fin (((mvPolyAux_151 𝒜 δ f).idealMvPolynomial i).map (polynomialAlgNumbers c x)).natDegree) :=
    { Θ := Θ, ρ := ρ, s := s, inj := ⟨hIsIntegralEq_15, integrableAux_22⟩, oneLtLog := ⟨hΘ, hρ⟩, polyMvP := hs }
  obtain ⟨T, r', hElimEq_2, hok, hr', hrange⟩ := ((hcert (WittVector p Ω) (polynomialAlgNumbers c x)).2 _ _ S).2 hunit
  obtain ⟨hTs, hEp_4, hPowBound_72, submodMatrix_216, hEqAux_37⟩ := hElimEq_2
  have hrrAux : r' = r := funext fun a => (hunit.pow N).mul_left_cancel ((hr' a).trans (hr a).symm)
  have idealSpan_48 : T.fmA ⊆ Set.range r := by
    rw [← hrrAux, hrange]
  have hCoeffDistinct_4 : T.vp.coeff 0 ≠ 0 := by
    rw [hEp_4]
    exact coeffNeZero_2 hHcertWittVector_2
  have hcard : ∀ i, Fintype.card (Fin (((mvPolyAux_151 𝒜 δ f).idealMvPolynomial i).map (polynomialAlgNumbers c x)).natDegree) ≤ δ := by
    intro i
    rw [Fintype.card_fin, hNatDegreeEqGetD]
    exact mulRightAux i
  have hmainA : ∀ a, ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev (ResGeo.PFC p) _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0))
        fun i => T.z i (T.s i a)) R := by
    intro a
    refine hform Ω x' (Θ a) (fun j => (T.y j a).coeff 0) (fun i => T.z i (T.s i a)) ((T.be a).coeff 0)
      (isUnitCoeff_3 hIsUnitEq) (fun j _ => by rw [hEp a]) ?_ ?_ ?_
    · intro j
      have h := (hEqAux_37 a).2.2 j
      rw [hDx, hboundAux, aevalEqEvalEval] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
    · intro i
      have e : polynomialAlgNumbers c x' 𝒜.D * T.z i (T.s i a) =
          sub4 c x' (sub4 c x' (Θ a) (𝒜.polyMvP (f.getD 𝒜.inf) i)) (𝒜.zzA (f.getD 𝒜.inf) i) := by
        have h := (submodMatrix_216 i (T.s i a)).2.2
        rw [hDx] at h
        rw [h, hTs]
        show ((mvPolyAux_151 𝒜 δ f).zzA i).eval₂ (polynomialAlgNumbers c x) (ρ i (s i a)) = _
        rw [← hs i a, hGetDEq_2, hSubmodFrameEq, aevalEqEvalEval, aevalEqEvalEval]
      exact fun j _ => by rw [e]
    · have h := (hEqAux_37 a).2.1
      rw [hDx, nthAux, aevalEqEvalEval] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
  obtain ⟨c₁, hc₁, hc₀⟩ := hCNotMemAdjoin p (ResGeo.PFC p) Ω infPlace k η ζ _ (Fin M) _ T r
    (ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀) R hn hcard hok hCoeffDistinct_4 idealSpan_48 hR1 hR2Impl hmainA
  obtain ⟨R', hR', rfl⟩ := Submodule.mem_map.1 hc₁
  refine ⟨R', hR', ?_⟩
  rw [hc₀, hPowBound_72, hInrEq_9]
  rfl
end Arithmetic.submoduleMatrix.Loc
end
end

/- P.M74402 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.Loc.Sized
open Polynomial APF APF.PPM.WCP Arithmetic.V.UniformlyEncardCond
/-- 规定各维特分量所需的子模条件。 -/ def PrimeCharPCond_157 (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, OfEquivEquivCond p K n x c (g.coeff k)) → g.eval θ = 0 → u * ((derivative g).eval θ).coeff 0 = 1 →
    OfEquivEquivCond p K n x c (WittVector.teichmuller p (θ.coeff 0)) → OfEquivEquivCond p K n x c (WittVector.teichmuller p u) →
    OfEquivEquivCond p K n x c' θ
/-- 要求存在满足所列约束的 c₁。 -/ def PrimeCharPCond_214 (δ n isAdicIdeal2 : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharP K p] [Field Ω] [Algebra K Ω] (infPlace k : ℕ) (η ζ A η' : Type)
    (E : ζ → Type) [Fintype η] [Fintype ζ] [Fintype A] [Nonempty A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (T : MatrixAux (WittVector p Ω) η ζ A E) (r : η' → WittVector p Ω) (c₀ : Ω) (R : psIdl K fun _ : η ⊕ ζ => n),
    0 < n → (∀ i, Fintype.card (E i) ≤ δ) → T.SrLam (isAdicIdeal2 * infPlace) (k2A isAdicIdeal2 infPlace k) → T.vp.coeff 0 ≠ 0 →
    T.fmA ⊆ Set.range r → R ∈ smDep p _ K 1 k → R ∈ smDep p _ K (Sum.elim 0 1) infPlace →
    (∀ a, c₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) →
    ∃ c₁ ∈ Arithmetic.V.UniformlyEncardCond.submodAux_17 p K n r (2 * k2A isAdicIdeal2 infPlace k + 2 : ℕ), c₀ = T.β.coeff 0 ^ p ^ (n - 1) * c₁
/-- 证明条件 PrimeCharPCond_157。 -/ theorem huSubsingletonOrNontrivial (hs : PrimeCharPCond_2) (G c n : ℕ) : PrimeCharPCond_157 G c n (natDegreeMvPoly G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg oneLeExpExp hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, hMulEqSubmatrix, -, int, hMonoInt, mulI, -⟩ := hs p K n η S x
  have hByEq_45 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → OfEquivEquivCond p K n x a z → OfEquivEquivCond p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have hWittVectorEq_9 : ∀ a : ℕ, OfEquivEquivCond p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have hWittVector_4 : ∀ {a : ℕ} {z : WittVector p S}, OfEquivEquivCond p K n x a z → ∀ m : ℕ,
      OfEquivEquivCond p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have powerInvariant_J : ∀ {a : ℝ} {y : S}, y ∈ submodAux_17 p K n x a → ∀ m : ℕ, y ^ m ∈ submodAux_17 p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact hMulEqSubmatrix _ _ _ _ ih hy
  have hWittVectorMembership : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, OfEquivEquivCond p K n x C (f k)) →
      OfEquivEquivCond p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (OfEquivEquivCond p K n x C) (fun a b ha hb => (hMonoInt C a b ha hb).1) (hWittVectorEq_9 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ submodAux_17 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := powerInvariant_J h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ submodAux_17 p K n x (natDegreeMvPoly G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show natDegreeMvPoly G c 0 = c from rfl]
      exact h1
    | succ i =>
      have hIcoMem : OfEquivEquivCond p K n x (natDegreeMvPoly G c i) (mvPowerSeries_5 θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [mvPowerSeries_5, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast monotoneAux_14 G c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [mvPowerSeries_5, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have htRank : OfEquivEquivCond p K n x (c + G * natDegreeMvPoly G c i : ℕ) (g.eval (mvPowerSeries_5 θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine hWittVectorMembership _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact hByEq_45 (by gcongr) (mulI _ _ _ _ (hg k) (hWittVector_4 hIcoMem k))
      have hidAux := evalEq_46 (j := i + 1) g θ (by omega)
      rw [oneLeExpExp] at hidAux
      simp only [WittVector.zero_coeff] at hidAux
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have naturalAux_59 : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (mvPowerSeries_5 θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * hidAux.symm - θ.coeff (i + 1) * hD
      rw [naturalAux_59]
      refine Submodule.neg_mem _ ?_
      have hm := hMulEqSubmatrix _ _ _ _ (hu0 (i + 1) hj) (htRank (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * natDegreeMvPoly G c i) ≤ natDegreeMvPoly G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * natDegreeMvPoly G c i
        nlinarith [Nat.zero_le (natDegreeMvPoly G c i)]
      calc _ = ((c + (c + G * natDegreeMvPoly G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast monotoneAux_14 G c hj.le) (main j hj)
open Arithmetic.submoduleMatrix.Loc.ArithCond_263 in
/-- 证明条件 PrimeCharPCond_214 δ n (c₂ + 1)。 -/ theorem infinitePlaceCharP (hSLImpl : PrimeCharPCond_2) (hCIImpl : PrimeCharPCond_41) (epAux_4 : UnivEraseCond) (hTB : SubmodMonotoneCond) {δ n c₁ c₂ : ℕ}
    (hc₁ : PrimeCharPCond_157 δ 2 n c₁) (hc₂ : PrimeCharPCond_157 1 (3 + δ * c₁) n c₂) : PrimeCharPCond_214 δ n (c₂ + 1) := by
  intro p _ K Ω _ _ _ _ infPlace k η ζ A η' E _ _ _ _ _ _ T r c₀ R hn hE ep3 hvp idealSpan_48 aevalCoeff_5 hTrdegEqBy_2 hc₀
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set q := p ^ (n - 1) with hq
  set coeffAux_68 := T.vp.coeff 0 with hCoeffDistinct_4
  set k₂ := k2A (c₂ + 1) infPlace k with hk₂
  let st : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → WittVector p Ω := fun j a =>
    j.elim ![1, T.vp, T.aLePow a] (Sum.elim (T.y · a) fun v => ![T.polyMvP v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)
  let t : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → Ω := fun j a => (st j a).coeff 0
  let x := finsuppMembership r t
  let u : A → Ω := fun _ => coeffAux_68⁻¹
  let x' : Option (η' ⊕ (Fin 3 ⊕ η ⊕ Fin 3 × ζ)) → WittVector p (A → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u) x
  have hx : ∀ l, OfEquivEquivCond p K n x 1 (x l) := (hSLImpl p K n _ _ x).2.2.2.1
  have hx' : ∀ o, OfEquivEquivCond p K n x' 1 (x' o) := (hSLImpl p K n _ _ x').2.2.2.1
  have hmul' : ∀ (c c' : ℕ) a b, OfEquivEquivCond p K n x' c a → OfEquivEquivCond p K n x' c' b →
      OfEquivEquivCond p K n x' (c + c' : ℕ) (a * b) := (hSLImpl p K n _ _ x').2.2.2.2.2.2.1
  have hconst : ∀ l, OfEquivEquivCond p K n x' (1 : ℕ) (WittVector.map (Pi.constRingHom A Ω) (r l)) := fun l => by
    rw [Nat.cast_one]; exact hx' (some (.inl l))
  have hWittVectorEq_3 : ∀ j, OfEquivEquivCond p K n x' (1 : ℕ) (WittVector.teichmuller p (t j)) := fun j => by
    rw [Nat.cast_one]; exact hx' (some (.inr j))
  have hu : OfEquivEquivCond p K n x' (1 : ℕ) (WittVector.teichmuller p u) := by rw [Nat.cast_one]; exact hx' none
  have hinv : ∀ j, OfEquivEquivCond p K n x' (2 : ℕ) (WittVector.teichmuller p fun a => t j a * coeffAux_68⁻¹) := fun j => by
    have := hmul' 1 1 _ _ (hWittVectorEq_3 j) hu
    rw [← map_mul] at this
    exact this
  let Θ : ζ → WittVector p (A → Ω) := fun i => wittVector_11 fun a => T.polyMvP i (T.s i a)
  have hProjEqProjEq : ∀ i a, proj a (Θ i) = T.polyMvP i (T.s i a) := fun i a => projEq_12 _ a
  have hderAux : ∀ i τ, (derivative (∏ σ, (X - C (T.polyMvP i σ)))).eval (T.polyMvP i τ) = T.g' i τ := fun i τ => by
    have := epAux_4 _ _ (T.polyMvP i) 1 τ
    simp only [Pi.one_apply, map_one, one_mul] at this
    rw [derivative_prod_finset, MatrixAux.g', ← this]
    simp
  have hΘ : ∀ i, OfEquivEquivCond p K n x' c₁ (Θ i) := fun i => by
    refine hc₁ p K _ (A → Ω) x' ((∏ σ, (X - C (T.polyMvP i σ))).map (WittVector.map (Pi.constRingHom A Ω))) (Θ i)
      (fun a => t (.inr (.inr (1, i))) a * coeffAux_68⁻¹) ?_ ?_ ?_ ?_ ?_ ?_
    · exact natDegree_map_le.trans ((natDegreeLeCard_2 _).trans (hE i))
    · intro m
      obtain ⟨l, hl⟩ := idealSpan_48 (Or.inr (Or.inl ⟨i, m, Or.inl rfl⟩))
      rw [coeff_map, ← hl]
      exact gcongrAux hSLImpl (hconst l) (by norm_num)
    · refine wEq_3 fun a => ?_
      rw [projEqEval, map_zero, hProjEqProjEq, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (T.s i a)) (by simp)
    · funext a
      have h := congrArg (fun w => w.coeff 0) (ep3.1 i a).1
      simp only [WittVector.mul_coeff_zero] at h
      rw [Pi.mul_apply, Pi.one_apply, coeffEqProj, derivative_map, projEqEval, hProjEqProjEq, hderAux]
      show (T.ia i a).coeff 0 * coeffAux_68⁻¹ * (T.g' i (T.s i a)).coeff 0 = 1
      rw [mul_right_comm, h, mul_inv_cancel₀ hvp]
    · exact gcongrAux hSLImpl (hWittVectorEq_3 (.inr (.inr (0, i)))) (by norm_num)
    · exact hinv _
  let wittVector_123 : ∀ i, (E i → WittVector p Ω) → (WittVector p (A → Ω))[X] :=
    fun i b => (T.zeroNeEval i b).map (WittVector.map (Pi.constRingHom A Ω))
  let L' : ζ → WittVector p (A → Ω) := fun i => (wittVector_123 i (T.ep' i)).eval (Θ i)
  let L : ζ → WittVector p (A → Ω) := fun i => (wittVector_123 i (T.ep' i * T.z i)).eval (Θ i)
  let Z : ζ → WittVector p (A → Ω) := fun i => wittVector_11 fun a => T.z i (T.s i a)
  have realAux_45 : ∀ i a, proj a (Z i) = T.z i (T.s i a) := fun i a => projEq_12 _ a
  have hProjEqEp : ∀ i a, proj a (L' i) = T.ep' i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [projEqEval, hProjEqProjEq]; exact epAux_4 _ _ (T.polyMvP i) (T.ep' i) (T.s i a)
  have hpL : ∀ i a, proj a (L i) = T.ep' i (T.s i a) * T.z i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [projEqEval, hProjEqProjEq]; exact epAux_4 _ _ (T.polyMvP i) (T.ep' i * T.z i) (T.s i a)
  have hL' : ∀ i, OfEquivEquivCond p K n x' (1 + δ * c₁ : ℕ) (L' i) := fun i =>
    evalAux_3 hSLImpl x' _ (natDegree_map_le.trans ((univLeCard4 _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := idealSpan_48 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inl rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hL : ∀ i, OfEquivEquivCond p K n x' (1 + δ * c₁ : ℕ) (L i) := fun i =>
    evalAux_3 hSLImpl x' _ (natDegree_map_le.trans ((univLeCard4 _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := idealSpan_48 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inr rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hZImpl : ∀ i, OfEquivEquivCond p K n x' c₂ (Z i) := fun i => by
    have hb : ∀ a, (T.ib i a).coeff 0 * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = coeffAux_68 := by
      intro a
      have h := congrArg (fun w => w.coeff 0) (ep3.1 i a).2
      simpa only [WittVector.mul_coeff_zero] using h
    refine hc₂ p K _ (A → Ω) x' (C (L' i) * X + C (-L i)) (Z i)
      (fun a => t (.inr (.inr (2, i))) a * coeffAux_68⁻¹) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [add_zero]; exact gcongrAux hSLImpl (hL' i) (by push_cast; linarith)
      · rw [zero_add]
        exact gcongrAux hSLImpl (((hSLImpl p K n _ _ x').2.2.2.2.2.1 _ _ _ (hL i) (hL i)).2) (by push_cast; linarith)
      · rw [add_zero]; exact gcongrAux hSLImpl (wittVector_12 hSLImpl x' 0) (by push_cast; positivity)
    · refine wEq_3 fun a => ?_
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_neg, map_add, map_mul, map_neg, map_zero, hProjEqEp, hpL, realAux_45]
      ring
    · funext a
      simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [Pi.mul_apply, Pi.one_apply, coeffEqProj, hProjEqEp, WittVector.mul_coeff_zero]
      show (T.ib i a).coeff 0 * coeffAux_68⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = 1
      rw [mul_right_comm, hb, mul_inv_cancel₀ hvp]
    · have he : (Z i).coeff 0 = (fun a => t (.inr (.inr (2, i))) a * coeffAux_68⁻¹) * (L i).coeff 0 := by
        funext a
        rw [Pi.mul_apply, coeffEqProj (L i), hpL, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero]
        show (T.z i (T.s i a)).coeff 0 = (T.ib i a).coeff 0 * coeffAux_68⁻¹ *
          ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)
        rw [show (T.ib i a).coeff 0 * coeffAux_68⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 *
          (T.g' i (T.s i a)).coeff 0) = (T.z i (T.s i a)).coeff 0 * ((T.ib i a).coeff 0 *
          ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)) * coeffAux_68⁻¹ by ring, hb, mul_assoc,
          mul_inv_cancel₀ hvp, mul_one]
      rw [he, map_mul]
      exact gcongrAux hSLImpl (hmul' _ _ _ _ (hinv _) (wittVectorTeichmuller_8 (hL i))) (by push_cast; linarith)
    · exact gcongrAux hSLImpl (hinv _) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (δ * c₁)])
  let Y : η → WittVector p (A → Ω) := fun j => x (.inr (.inr (.inl j)))
  have hvAux : OfEquivEquivCond p K n x 1 (WittVector.teichmuller p fun _ : A => coeffAux_68) := hx (.inr (.inl 1))
  have hclear := elimMemAdd hSLImpl hCIImpl hn x (fun _ => coeffAux_68) u (funext fun _ => mul_inv_cancel₀ hvp) hvAux Y (fun j => hx _)
    Z c₂ hZImpl R k infPlace aevalCoeff_5 hTrdegEqBy_2
  have hLogBound_46 := comapLinMap hSLImpl (coeffMemPow_2 hn (hx (.inr (.inl 2)))) q
  have hvv := comapLinMap hSLImpl (coeffMemPow_2 hn hvAux) (infPlace * q)
  rw [powEqOne_16] at hLogBound_46
  rw [Nat.cast_mul, mul_assoc, powEqOne_16, mul_one] at hvv
  have hW := (hSLImpl p K n _ _ x).2.2.1 _ _ _ _ ((hSLImpl p K n _ _ x).2.2.1 _ _ _ _ hLogBound_46 hvv) hclear
  obtain ⟨RingExpCharExpCharTheory, hQW, hWeq⟩ := Submodule.mem_map.1 (sMemSubmod hSLImpl hW (show _ ≤ ((k₂ : ℕ) : ℝ) by
    simp only [hk₂, k2A]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) infPlace,
      Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) (c₂ * infPlace)]))
  have hWa : ∀ a, ev K _ x RingExpCharExpCharTheory a = (T.aLePow a).coeff 0 ^ q * coeffAux_68 ^ (infPlace * q) * (coeffAux_68 ^ (c₂ * infPlace * q) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) := by
    intro a
    have h := congrFun hWeq a
    rw [AlgHom.toLinearMap_apply] at h
    rw [h, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, dep2]
    congr 3
    refine congrArg _ (funext fun l => ?_)
    rcases l with j | i
    · simp [Y, x, finsuppMembership, projEqWittVector, t, st]
    · exact realAux_45 i a
  have htrace := traceMembership hSLImpl hTB hn r t (fun a => (T.epImpl a).coeff 0) (.inl 0)
    (fun a => WittVector.one_coeff_zero p Ω) (fun j m => by
      obtain ⟨l, hl⟩ := idealSpan_48 (Or.inr (Or.inr (Or.inl ⟨j, m, rfl⟩)))
      have hmapAux : (∏ a, (X - C (T.matrixAux_43 j a))).map WittVector.constantCoeff =
          ∏ a, (X - C ((T.epImpl a).coeff 0 * t j a)) := by
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Polynomial.map_sub, map_X, map_C]
        exact congrArg (fun c => X - C c) (WittVector.mul_coeff_zero _ _)
      rw [← hmapAux, coeff_map, ← hl]
      exact coeffMemPow_2 hn ((hSLImpl p K n _ _ r).2.2.2.1 l)) (fun μ hμ => by
      obtain ⟨l, hl⟩ := idealSpan_48 (Or.inr (Or.inr (Or.inr ⟨μ, hμ, rfl⟩)))
      have h : ∑ a, ∏ j, ((T.epImpl a).coeff 0 * t j a) ^ μ j =
          WittVector.constantCoeff (∑ a, ∏ j, T.matrixAux_43 j a ^ μ j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        exact congrArg (· ^ μ j) (WittVector.mul_coeff_zero _ _).symm
      rw [h, ← hl]
      exact coeffMemPow_2 hn ((hSLImpl p K n _ _ r).2.2.2.1 l)) RingExpCharExpCharTheory k₂ hQW
  obtain ⟨l₀, hl₀⟩ := idealSpan_48 (Or.inl rfl)
  have hValLeOne := comapLinMap hSLImpl (coeffMemPow_2 hn ((hSLImpl p K n _ _ r).2.2.2.1 l₀)) q
  rw [powEqOne_16, hl₀] at hValLeOne
  refine ⟨T.fldNorm.coeff 0 ^ q * ∑ a, (T.epImpl a).coeff 0 ^ (q * k₂) * ev K _ x RingExpCharExpCharTheory a,
    sMemSubmod hSLImpl ((hSLImpl p K n _ _ r).2.2.1 _ _ _ _ hValLeOne htrace) (by push_cast; linarith), ?_⟩
  have hbe : ∀ a, (T.be a).coeff 0 = (T.aLePow a).coeff 0 * T.β.coeff 0 * coeffAux_68 ^ ((c₂ + 1) * infPlace + 1) := fun a => by
    rw [← (ep3.2.1 a), WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeffEq_4]
  have hCoeffEq_32 : coeffAux_68 = T.fldNorm.coeff 0 * ∑ a, (T.epImpl a).coeff 0 ^ k₂ := by
    have h := congrArg WittVector.constantCoeff ep3.2.2
    simp only [map_mul, map_sum, map_pow] at h
    exact h.symm
  have key : ∀ a, c₀ = T.β.coeff 0 ^ q * coeffAux_68 ^ q * ev K _ x RingExpCharExpCharTheory a := fun a => by
    rw [hWa a, hc₀ a, hbe a]
    ring
  have isIntegralAux_184 : (∑ a, (T.epImpl a).coeff 0 ^ k₂) ^ q = ∑ a, (T.epImpl a).coeff 0 ^ (q * k₂) := by
    rw [hq, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun a _ => by rw [← pow_mul, mul_comm]
  apply mul_right_cancel₀ (pow_ne_zero q hvp)
  rw [show c₀ * coeffAux_68 ^ q = c₀ * (T.fldNorm.coeff 0 ^ q * ∑ a, (T.epImpl a).coeff 0 ^ (q * k₂)) by
    rw [hCoeffEq_32, mul_pow, isIntegralAux_184]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [key a]
  ring
open Arithmetic.submoduleMatrix.Core in
/-- 证明条件 AlgInfinitePlaceCond_2。 -/ theorem infinitePlaceHcert (epAux_5 : PrimeCharPCond_36) {δ n isAdicIdeal2 : ℕ} (hCNotMemAdjoin : PrimeCharPCond_214 δ n isAdicIdeal2) : AlgInfinitePlaceCond_2 δ n isAdicIdeal2 := by
  intro γ σ ν η ζ φ _ _ 𝒜 infPlace k M N f D' b c p _ Ω _ _ _ x r Q₀ R hn hW mulRightAux hcert infinitePlaceHcert_2 hR1 hR2Impl hform hD' hr
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (ResGeo.PFC p) Ω).injective p
  set up := (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) (toLexE (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  set x' : σ ⊕ ν → WittVector p Ω := x ∘ toLexE
  have hcomp : (polynomialAlgNumbers c x).comp up = polynomialAlgNumbers c x' := renameEq_13 c x toLexE
  have aevalEqEvalEval : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (t : WittVector p Ω),
      (P.map up).eval₂ (polynomialAlgNumbers c x) t = sub4 c x' t P := by
    intro P t
    rw [eval₂_map, hcomp]
    rfl
  have smoothCurve_4 : (mvPolyAux_151 𝒜 δ f).W = 𝒜.W.map up := rfl
  have hGetDEq : ∀ i, (mvPolyAux_151 𝒜 δ f).idealMvPolynomial i = (𝒜.idealMvPolynomial (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hSubmodFrameEq : ∀ i, (mvPolyAux_151 𝒜 δ f).polyMvP i = (𝒜.polyMvP (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hGetDEq_2 : ∀ i, (mvPolyAux_151 𝒜 δ f).zzA i = (𝒜.zzA (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hboundAux : ∀ j, (mvPolyAux_151 𝒜 δ f).y j = (𝒜.y (f.getD 𝒜.inf) j).map up := fun _ => rfl
  have nthAux : (mvPolyAux_151 𝒜 δ f).be = (𝒜.be (f.getD 𝒜.inf)).map up := rfl
  have hDx : polynomialAlgNumbers c x (mvPolyAux_151 𝒜 δ f).D = polynomialAlgNumbers c x' 𝒜.D := by
    rw [← hcomp]
    rfl
  have hInrEq_9 : polynomialAlgNumbers c x (mvPolyAux_151 𝒜 δ f).β = x (evalEqUniv f (.inr (.inr 1))) := mvPolyEq_303 c x _
  have hunit : IsUnit (polynomialAlgNumbers c x D') := WittVector.isUnit_of_coeff_zero_ne_zero _ hD'
  obtain ⟨hValEqOne, hHcertWittVector_2, hHcertWittVector_3, hHcertWittVector⟩ := (hcert (WittVector p Ω) (polynomialAlgNumbers c x)).1 hunit
  have hIsUnitEq : IsUnit (polynomialAlgNumbers c x' 𝒜.D) := hDx ▸ hValEqOne
  have roots : ∀ P : (WittVector p Ω)[X], P.Monic → P.Separable →
      ∃ Θ : Fin P.natDegree → WittVector p Ω, P = ∏ i, (X - C (Θ i)) ∧ Function.Injective Θ := by
    intro P hP hs
    obtain ⟨Θ, h, hinj⟩ := epAux_5 p Ω P hP hs.map
    exact ⟨Θ, h, fun i j hij => hinj (congrArg (fun w : WittVector p Ω => w.coeff 0) hij)⟩
  have hMonicEqPoly_2 : ((mvPolyAux_151 𝒜 δ f).W.map (polynomialAlgNumbers c x)).Monic := by
    rw [smoothCurve_4]
    exact (𝒜.monic.1.map up).map _
  have hMonicEqBy_2 : ∀ i, (((mvPolyAux_151 𝒜 δ f).idealMvPolynomial i).map (polynomialAlgNumbers c x)).Monic := by
    intro i
    rw [hGetDEq]
    exact ((𝒜.monic.2 _ i).map up).map _
  obtain ⟨Θ, hΘ, hIsIntegralEq_15⟩ := roots _ hMonicEqPoly_2 hHcertWittVector_3
  choose ρ hρ integrableAux_22 using fun i => roots _ (hMonicEqBy_2 i) (hHcertWittVector i)
  have hNatDegreeEq_12 : ((mvPolyAux_151 𝒜 δ f).W.map (polynomialAlgNumbers c x)).natDegree = 𝒜.W.natDegree := by
    rw [smoothCurve_4, (𝒜.monic.1.map up).natDegree_map, 𝒜.monic.1.natDegree_map]
  have hNatDegreeEqGetD : ∀ i, (((mvPolyAux_151 𝒜 δ f).idealMvPolynomial i).map (polynomialAlgNumbers c x)).natDegree = (𝒜.idealMvPolynomial (f.getD 𝒜.inf) i).natDegree := by
    intro i
    rw [hGetDEq, ((𝒜.monic.2 _ i).map up).natDegree_map, (𝒜.monic.2 _ i).natDegree_map]
  have : Nonempty (Fin ((mvPolyAux_151 𝒜 δ f).W.map (polynomialAlgNumbers c x)).natDegree) := ⟨⟨0, by rw [hNatDegreeEq_12]; exact hW⟩⟩
  have hEp : ∀ a, sub4 c x' (Θ a) 𝒜.W = 0 := by
    intro a
    have h0 : ((mvPolyAux_151 𝒜 δ f).W.map (polynomialAlgNumbers c x)).eval (Θ a) = 0 := by
      rw [hΘ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    rw [eval_map, smoothCurve_4, aevalEqEvalEval] at h0
    exact h0
  have hs : ∀ i a, ∃ s, ((mvPolyAux_151 𝒜 δ f).polyMvP i).eval₂ (polynomialAlgNumbers c x) (Θ a) = ρ i s := by
    intro i a
    have h0 : (((mvPolyAux_151 𝒜 δ f).idealMvPolynomial i).map (polynomialAlgNumbers c x)).eval (((mvPolyAux_151 𝒜 δ f).polyMvP i).eval₂ (polynomialAlgNumbers c x) (Θ a)) = 0 := by
      rw [eval_map, hGetDEq, hSubmodFrameEq, aevalEqEvalEval, aevalEqEvalEval]
      exact (infinitePlaceHcert_2 (WittVector p Ω) x' (Θ a) hIsUnitEq (hEp a)).2 _ i
    rw [hρ i, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨s, -, hs⟩ := h0
    exact ⟨s, by simpa [sub_eq_zero] using hs⟩
  choose s hs using hs
  let S : (mvPolyAux_151 𝒜 δ f).InjNat (polynomialAlgNumbers c x) (Fin ((mvPolyAux_151 𝒜 δ f).W.map (polynomialAlgNumbers c x)).natDegree)
      (fun i => Fin (((mvPolyAux_151 𝒜 δ f).idealMvPolynomial i).map (polynomialAlgNumbers c x)).natDegree) :=
    { Θ := Θ, ρ := ρ, s := s, inj := ⟨hIsIntegralEq_15, integrableAux_22⟩, oneLtLog := ⟨hΘ, hρ⟩, polyMvP := hs }
  obtain ⟨T, r', hElimEq_2, hok, hr', hrange⟩ := ((hcert (WittVector p Ω) (polynomialAlgNumbers c x)).2 _ _ S).2 hunit
  obtain ⟨hTs, hEp_4, hPowBound_72, submodMatrix_216, hEqAux_37⟩ := hElimEq_2
  have hrrAux : r' = r := funext fun a => (hunit.pow N).mul_left_cancel ((hr' a).trans (hr a).symm)
  have idealSpan_48 : T.fmA ⊆ Set.range r := by
    rw [← hrrAux, hrange]
  have hCoeffDistinct_4 : T.vp.coeff 0 ≠ 0 := by
    rw [hEp_4]
    exact coeffNeZero_2 hHcertWittVector_2
  have hcard : ∀ i, Fintype.card (Fin (((mvPolyAux_151 𝒜 δ f).idealMvPolynomial i).map (polynomialAlgNumbers c x)).natDegree) ≤ δ := by
    intro i
    rw [Fintype.card_fin, hNatDegreeEqGetD]
    exact mulRightAux i
  have hmainA : ∀ a, ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev (ResGeo.PFC p) _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0))
        fun i => T.z i (T.s i a)) R := by
    intro a
    refine hform Ω x' (Θ a) (fun j => (T.y j a).coeff 0) (fun i => T.z i (T.s i a)) ((T.be a).coeff 0)
      (isUnitCoeff_3 hIsUnitEq) (fun j _ => by rw [hEp a]) ?_ ?_ ?_
    · intro j
      have h := (hEqAux_37 a).2.2 j
      rw [hDx, hboundAux, aevalEqEvalEval] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
    · intro i
      have e : polynomialAlgNumbers c x' 𝒜.D * T.z i (T.s i a) =
          sub4 c x' (sub4 c x' (Θ a) (𝒜.polyMvP (f.getD 𝒜.inf) i)) (𝒜.zzA (f.getD 𝒜.inf) i) := by
        have h := (submodMatrix_216 i (T.s i a)).2.2
        rw [hDx] at h
        rw [h, hTs]
        show ((mvPolyAux_151 𝒜 δ f).zzA i).eval₂ (polynomialAlgNumbers c x) (ρ i (s i a)) = _
        rw [← hs i a, hGetDEq_2, hSubmodFrameEq, aevalEqEvalEval, aevalEqEvalEval]
      exact fun j _ => by rw [e]
    · have h := (hEqAux_37 a).2.1
      rw [hDx, nthAux, aevalEqEvalEval] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
  obtain ⟨c₁, hc₁, hc₀⟩ := hCNotMemAdjoin p (ResGeo.PFC p) Ω infPlace k η ζ _ (Fin M) _ T r
    (ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀) R hn hcard hok hCoeffDistinct_4 idealSpan_48 hR1 hR2Impl hmainA
  obtain ⟨R', hR', rfl⟩ := Submodule.mem_map.1 hc₁
  refine ⟨R', hR', ?_⟩
  rw [hc₀, hPowBound_72, hInrEq_9]
  rfl
/-- 用次数定义 arithmeticSubmodMatrix_30。 -/ def arithmeticSubmodMatrix_30 (δ n : ℕ) : ℕ := natDegreeMvPoly 1 (3 + δ * natDegreeMvPoly δ 2 n) n + 1
/-- 估计 natDegreeMvPoly G c n 的上界。 -/ theorem leTransMonotoneLe {G c n G' c' n' : ℕ} (hG : G ≤ G') (hc : c ≤ c') (hn : n ≤ n') :
    natDegreeMvPoly G c n ≤ natDegreeMvPoly G' c' n' := by
  refine le_trans ?_ (monotoneAux_14 G' c' hn)
  clear hn
  induction n with
  | zero => exact hc
  | succ n ih => exact Nat.add_le_add (Nat.mul_le_mul_left 2 hc) (Nat.mul_le_mul (Nat.succ_le_succ hG) ih)
/-- 估计 arithmeticSubmodMatrix_30 δ n 的上界。 -/ theorem succLeSuccLeRflLe {δ n g : ℕ} (hδ : δ ≤ g) (hn : n ≤ g) : arithmeticSubmodMatrix_30 δ n ≤ arithmeticSubmodMatrix_30 g g :=
  Nat.succ_le_succ (leTransMonotoneLe le_rfl (Nat.add_le_add_left (Nat.mul_le_mul hδ (leTransMonotoneLe hδ le_rfl hn)) 3) hn)
/-- 证明条件 AlgInfinitePlaceCond_2。 -/ theorem arithmeticSubmodMatrix_66 (hSLImpl : PrimeCharPCond_2) (hCIImpl : PrimeCharPCond_41) (epAux_4 : UnivEraseCond) (hTB : SubmodMonotoneCond) (hW : PrimeCharPCond_36) (δ n : ℕ) :
    AlgInfinitePlaceCond_2 δ n (arithmeticSubmodMatrix_30 δ n) :=
  infinitePlaceHcert hW (infinitePlaceCharP hSLImpl hCIImpl epAux_4 hTB (huSubsingletonOrNontrivial hSLImpl _ _ _) (huSubsingletonOrNontrivial hSLImpl _ _ _))
end Arithmetic.submoduleMatrix.Loc.Sized
end
end

end
