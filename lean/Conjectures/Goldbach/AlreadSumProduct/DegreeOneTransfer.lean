import Conjectures.Goldbach.AlreadSumProduct.BlowupSubstitution
import Conjectures.Goldbach.AlreadSumProduct.CharacteristicPElimination2
import Conjectures.Goldbach.AlreadSumProduct.SharpInequalityAssembly
import Conjectures.Goldbach.AlreadSumProduct.SumProductEstimates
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

/-! 把一次转移的条件化为整环上的关系。控制参数化方程中各项常数的依赖。 -/

/- P.M67441 -/
section
noncomputable section
namespace Arithmetic.V
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement
open Arithmetic.submoduleMatrix.Core (BinGauss)
/-- 用多元多项式定义 derivationAux_2。 -/ def derivationAux_2 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)
/-- 取值为 a.eval₂ (derivationAux_2 c x) Θ。 -/ def evalDerivation {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S := a.eval₂ (derivationAux_2 c x) Θ
/-- 规定 aeval c g = 0。 -/ def AevalCond_2 {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) : Prop := ∀ g ∈ I, aeval c g = 0
/-- 要求存在 H 使 H ≠ 0。 -/ def MvPolyAevalCond_2 {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧ eval t H = 0
/-- 用对数定义 infinitePlaceMult_2。 -/ def infinitePlaceMult_2 {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))))
/-- 汇集 D、W 等数据。 -/ structure UniformlyEncardCond (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic
namespace UniformlyEncardCond
variable {γ σ ν ζ φ : Type} (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ)
/-- 规定左端非零。 -/ def CharZeroMvPolyCond_2 (I : Ideal (MvPolynomial γ ℤ)) : Prop := ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S),
  AevalCond_2 I c → derivationAux_2 c x 𝒜.D ≠ 0 → evalDerivation c x Θ 𝒜.W = 0 → evalDerivation c x Θ (Polynomial.derivative 𝒜.W) ≠ 0
/-- 给出代入值的等价表达式。 -/ def FpDual (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResGeo.PFC p)) (f : φ)
    (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n) (R : psIdl (ResGeo.PFC p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S) (Θ β : WittVector p S)
    (Z : Pt p ζ S), let c' := fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)
    (derivationAux_2 c' x 𝒜.D).coeff 0 ≠ 0 → evalDerivation c' x Θ 𝒜.W = 0 →
    (∀ i, derivationAux_2 c' x 𝒜.D * Z i = evalDerivation c' x Θ (𝒜.z f i)) → derivationAux_2 c' x 𝒜.D * β = evalDerivation c' x Θ (𝒜.β f) →
    ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ Z R
/-- 要求存在 m 等，使所列约束同时成立。 -/ def AlgebraMapRedCond (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (ResGeo.PFC p), AevalCond_2 I c →
    ∃ (m : ℕ) (Q A : Fin m → psIdl (ResGeo.PFC p) fun _ : σ => n) (R : Fin m → φ → psIdl (ResGeo.PFC p) fun _ : ζ => n)
      (h : MvPolynomial σ (ResGeo.PFC p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ smDep p _ _ 1 k ∧ ∀ f, R i f ∈ smDep p _ _ 1 k ∧ 𝒜.FpDual p n c f (Q i) (R i f)
/-- 要求存在满足所列约束的 ρ。 -/ def NumFieldInfinitePlaceCond_17 (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C : ℝ) : Prop := ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → AevalCond_2 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → derivationAux_2 c t 𝒜.D ≠ 0 → evalDerivation c t ϑ 𝒜.W = 0 → (∀ f, evalDerivation c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (evalDerivation c t ϑ (𝒜.z (b w) i) / derivationAux_2 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (evalDerivation c t ϑ (𝒜.z (a v) i) / derivationAux_2 c t 𝒜.D) ≤ 1) →
      δ * J ≤ infinitePlaceMult_2 (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D) a b →
      MvPolyAevalCond_2 e (r * J) fun l => t (.inl l)
end UniformlyEncardCond
/-- 规定 NumFieldInfinitePlaceCond_17 的适用条件。 -/ def IdealMvPolyCond_21 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.CharZeroMvPolyCond_2 I → 𝒜.AlgebraMapRedCond I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, 𝒜.NumFieldInfinitePlaceCond_17 I d e δ C
/-- 规定所列各项导数条件。 -/ def AevalCondIsUnitCond {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), AevalCond_2 I c →
    IsUnit (derivationAux_2 c T 𝓜.dl) → evalDerivation c T Θ 𝓜.W = 0 → (∀ f, derivationAux_2 c T 𝓜.dl * v f = evalDerivation c T Θ (𝓜.el f)) →
    IsUnit (evalDerivation c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.primrecGtUnpair2 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, derivationAux_2 c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * derivationAux_2 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * derivationAux_2 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.primrecGtUnpair2 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.primrecGtUnpair2 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
/-- 要求存在 a 等，使所列约束同时成立。 -/ def AevalCondIsUnitCond_2 {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), AevalCond_2 I c →
    IsUnit (derivationAux_2 c T 𝓜.dl) → evalDerivation c T Θ 𝓜.W = 0 → (∀ f, derivationAux_2 c T 𝓜.dl * v f = evalDerivation c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * derivationAux_2 c T 𝓜.dl = 1 ∧ v e * evalDerivation c T Θ (Polynomial.derivative 𝓜.W) = 1
/-- 要求存在满足条件的自然数 e。 -/ def ModelIdealCond_9 (𝒟 : Set ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → AevalCondIsUnitCond 𝓜 I → AevalCondIsUnitCond_2 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          AevalCond_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          derivationAux_2 c t 𝓜.dl ≠ 0 → evalDerivation c t ϑ 𝓜.W = 0 → (∀ f, derivationAux_2 c t 𝓜.dl * v f = evalDerivation c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤ infinitePlaceMult (fun β => (v (𝓜.primrecGtUnpair2 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            MvPolyAevalCond_2 e (r * J) t
/-- 规定条件 IdealMvPolyCond_21 (· = 1)。 -/ def LiftCountCond_2 : Prop := ArithCond_64 → IdealMvPolyCond_21 (· = 1)
/-- 规定 IdealMvPolyCond_21 的适用条件。 -/ def ArithAbelianHeightsCond_5 : Prop := IdealMvPolyCond_21 (· = 1) → IdealMvPolyCond_21 fun _ => True
/-- 规定条件 ModelIdealCond_9 Set.univ。 -/ def SideCondFramesCond : Prop := (IdealMvPolyCond_21 fun _ => True) → ModelIdealCond_9 Set.univ
/-- 规定条件 MatFld 𝒟。 -/ def ArgCond_4 : Prop := ∀ 𝒟, ModelIdealCond_9 𝒟 → MatFld 𝒟
/-- 证明条件 UnivDualCondCond_2。 -/ theorem maxField (mvPolyDistinct : LiftCountCond_2) (cover : ArithAbelianHeightsCond_5) (model : SideCondFramesCond) (field : ArgCond_4) :
    UnivDualCondCond_2 := fun maxAux_9 => field _ (model (cover (mvPolyDistinct maxAux_9)))
/-- 证明条件 PairCond_2。 -/ theorem pairCond_4 (h : PairCond_4) : PairCond_2 := fun P m k N f hf d ε hε =>
  let ⟨U, hU⟩ := h P m k N f hf ε hε
  let ⟨C, hC⟩ := hU d
  ⟨U, C, hC⟩
end Arithmetic.V
end
end

/- P.M98072 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.MapModByMonicPowEqZeroIffTheory
open Polynomial Arithmetic.V
variable {π S : Type} [Field S] {s : ℕ}
/-- 用多元多项式定义 spec。 -/ def spec (p : π → S) : MvPolynomial (π ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) S :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (Sum.elim (fun k => MvPolynomial.C (p k)) MvPolynomial.X)
/-- 化简左端为 (a.map (spec p)).eval₂ ψ θ。 -/ theorem evalDerivationEqSpec (p : π → S) {K : Type} [Field K] (ψ : MvPolynomial (Fin s) S →+* K) (θ : K)
    (a : (MvPolynomial (π ⊕ Fin s) ℤ)[X]) :
    evalDerivation (fun k => ψ (MvPolynomial.C (p k))) (fun i => ψ (MvPolynomial.X i)) θ a = (a.map (spec p)).eval₂ ψ θ := by
  rw [eval₂_map]
  unfold evalDerivation
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [derivationAux_2]
  · cases i <;> simp [derivationAux_2, spec]
/-- 证明两组条件等价。 -/ theorem evalDerivationIffNatDegree (p : π → S) {W f : (MvPolynomial (π ⊕ Fin s) ℤ)[X]} (hW : W.Monic) :
    (∀ (K : Type) [Field K] [Algebra S K] (t : Fin s → K) (θ : K),
      evalDerivation (algebraMap S K ∘ p) t θ W = 0 → evalDerivation (algebraMap S K ∘ p) t θ f = 0) ↔
    (Polynomial.modByMonic (f ^ W.natDegree) W).map (spec p) = 0 := by
  have maximalIdealVal_2 : (W.map (spec p)).Monic := hW.map _
  have hdegAux : (W.map (spec (s := s) p)).natDegree = W.natDegree := hW.natDegree_map _
  constructor
  · intro hf
    rw [map_modByMonic _ hW, Polynomial.map_pow, ← hdegAux]
    refine NilpotentIffMemPrimePowerBasisAuxTheory.natDegreeEqZero maximalIdealVal_2 fun K _ _ θ hθ => ?_
    let _ : Algebra S K := ((algebraMap (MvPolynomial (Fin s) S) K).comp MvPolynomial.C).toAlgebra
    have h := hf K (fun i => algebraMap (MvPolynomial (Fin s) S) K (MvPolynomial.X i)) θ
    have e := evalDerivationEqSpec p (algebraMap (MvPolynomial (Fin s) S) K) θ
    simp only [Function.comp_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply] at h
    rw [e, e] at h
    exact h hθ
  · intro hF K _ _ t θ hθ
    set ψ : MvPolynomial (Fin s) S →+* K := MvPolynomial.eval₂Hom (algebraMap S K) t
    have e := evalDerivationEqSpec p ψ θ
    have hc : (fun k => ψ (MvPolynomial.C (p k))) = algebraMap S K ∘ p := by
      funext k; simp [ψ]
    have ht : (fun i => ψ (MvPolynomial.X i)) = t := by
      funext i; simp [ψ]
    rw [hc, ht] at e
    rw [e] at hθ ⊢
    have hsplit := modByMonic_add_div (f ^ W.natDegree) W
    have h2 := congrArg (fun q => (q.map (spec p)).eval₂ ψ θ) hsplit
    simp only [Polynomial.map_add, hF, Polynomial.map_mul, Polynomial.map_pow, eval₂_mul, eval₂_pow,
      hθ, zero_mul, zero_add] at h2
    exact pow_eq_zero_iff'.mp h2.symm |>.1
end Arithmetic.Variants.TowerComparisons.SubEqCases.MapModByMonicPowEqZeroIffTheory
end
end

/- P.M16508 -/
section
namespace Arithmetic.SuperellipticCurves.ExplicitInequalities
open MvPolynomial
/-- 按构造子分别给出 arithmeticExplicitInequalities_2 的值。 -/ def arithmeticExplicitInequalities_2 (Q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => arithmeticExplicitInequalities_2 Q j + Q (arithmeticExplicitInequalities_2 Q j) * (Q (arithmeticExplicitInequalities_2 Q j) + 1)
/-- 取值为 (2 ^ (r + 1) + 1) ^ ((r + 1) ^ m)。 -/ def arithmeticExplicitInequalities_23 (m r : ℕ) : ℕ := (2 ^ (r + 1) + 1) ^ ((r + 1) ^ m)
/-- 取值为 arithmeticExplicitInequalities_23 m r * r。 -/ def arIneq (m r : ℕ) : ℕ := arithmeticExplicitInequalities_23 m r * r
/-- 给出积的计算规则。 -/ def arithmeticExplicitInequalities_17 (k n s e J : ℕ) : ℕ := (k + 3) * (n + 2) * (J + 1) + (k + 2) * (n + 2) + s + e
/-- 给出和的计算规则。 -/ def arithmeticExplicitInequalities_54 (G : ℕ → ℕ) (k n s e J : ℕ) : ℕ := G (arithmeticExplicitInequalities_17 k n s e J) + e
/-- 用有限和定义 rangeAux_24。 -/ def rangeAux_24 (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (N k e K : ℕ) : ℕ :=
  let m := arithmeticExplicitInequalities_44 N k K + 1
  let J := arithmeticExplicitInequalities_46 N k
  let Q := fun s => G (arithmeticExplicitInequalities_17 k m s e J)
  B e (arithmeticExplicitInequalities_34 N k e K (∑ j ∈ Finset.range (k + 1), arithmeticExplicitInequalities_54 G k m (arithmeticExplicitInequalities_2 Q j) e J)) +
    ∑ j ∈ Finset.range (k + 1), arIneq (k + 1 + m) (Q (arithmeticExplicitInequalities_2 Q j))
noncomputable section
open NumberField Height IsDedekindDomain Real Module Arithmetic.SuperellipticCurves Arithmetic.V.EffectiveForm
/-- 要求存在满足所列约束的 j。 -/ def CharZeroMvPolyCond_67 : Prop :=
  ∀ (Q : ℕ → ℕ) (k : ℕ) (F : Type) [Field F] [CharZero F] (ρ : Fin (k + 1) → F), ρ 0 = 1 →
    ∃ j ≤ k, ∃ (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
      (∀ b, BddDegA (arithmeticExplicitInequalities_2 Q j) (E b)) ∧ AevalPderivCond T E ρ ∧
        ∀ H : MvPolynomial T ℤ, BddDegA (Q (arithmeticExplicitInequalities_2 Q j)) H → aeval (fun t : T => ρ t) H = 0 → H = 0
/-- 要求存在满足所列约束的 x。 -/ def MvPolyBddDegreeCond_13 : Prop :=
  ∀ (k n r : ℕ) (F : Type) [Field F] (ρ : Fin (k + 1) → F) (T : Finset (Fin (k + 1))),
    (∀ H : MvPolynomial T ℤ, BddDegA r H → aeval (fun t : T => ρ t) H = 0 → H = 0) →
    ∀ Y : Finset F, arIneq (k + 1 + n) r < Y.card → ∃ x : Fin n → F, (∀ i, x i ∈ Y) ∧
      ∀ H : MvPolynomial (T ⊕ Fin n) ℤ, BddDegA r H → aeval (Sum.elim (fun t : T => ρ t) x) H = 0 → H = 0
/-- 规定所列情形至少成立一种。 -/ def NumFieldFinrankCond_307 (G : ℕ → ℕ) : Prop :=
  ∀ (k n s e J : ℕ) (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L,
    InjectiveAevalEqCond ρ → ∀ (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
    (∀ b, BddDegA s (E b)) → AevalPderivCond T E ρ → ∀ x : Fin n → L, (∀ i, aevalEq_39 ρ (x i) ≠ 0) →
      (∃ H : MvPolynomial (T ⊕ Fin n) ℤ, H ≠ 0 ∧ BddDegA (G (arithmeticExplicitInequalities_17 k n s e J)) H ∧
        aeval (Sum.elim (fun t : T => ρ t) x) H = 0) ∨
      ∑ i, logHeightAevalEq ρ (x i) ≤ normFinrank_2 (heightOneSpectrum_7 ρ ∪ ⋃ i, heightOneSpectrum_9 ρ (x i)) +
        1 / ((J : ℝ) + 1) * (∑ i, logHeight₁ (x i) + logHeightAux_4 ρ) + log |(discr L : ℝ)| +
          arithmeticExplicitInequalities_54 G k n s e J
/-- 规定条件 NumFieldFinrankCond_307 G。 -/ def ArithCond_667 : Prop := ∀ G : ℕ → ℕ, Arithmetic.V.EffectiveLogDerivatives.MvPolyCardCond_7 G G → NumFieldFinrankCond_307 G
/-- 规定条件 HyperbolicCond_3 (rangeAux_24 G B)。 -/ def ArithExplicitInequalities_21 : Prop :=
  ∀ (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ), NumFieldFinrankCond_307 G → CharZeroMvPolyCond_67 → MvPolyBddDegreeCond_13 → HyperbolicNumFieldCond_2 →
    Arithmetic.PreperiodicPoints.ExplicitInequalities.NumFieldFinrankCond_99 B → HyperbolicCond_3 (rangeAux_24 G B)
end
end Arithmetic.SuperellipticCurves.ExplicitInequalities
end

/- P.M54182 -/
section
noncomputable section
namespace Arithmetic.SuperellipticCurves.ExplicitInequalities
open MvPolynomial Arithmetic.V.EffectiveForm
namespace MvPolyBddDegreeCond_13
/-- 分类得 (H.coeff m).natAbs ≤ 2 ^ r。 -/ theorem coeffLeSupport {σ : Type} {r : ℕ} {H : MvPolynomial σ ℤ} (hH : BddDegA r H) (m : σ →₀ ℕ) :
    (H.coeff m).natAbs ≤ 2 ^ r := by
  by_cases hm : m ∈ H.support
  · exact le_trans (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm) hH.2
  · rw [notMem_support_iff.1 hm]
    simp
/-- 证明 m i ≤ r。 -/ theorem finsuppNonneg_2 {σ : Type} {r : ℕ} {H : MvPolynomial σ ℤ} (hH : BddDegA r H) {m : σ →₀ ℕ}
    (hm : H.coeff m ≠ 0) (i : σ) : m i ≤ r := by
  have h1 := le_totalDegree (mem_support_iff.2 hm)
  have h2 : m i ≤ m.sum fun _ e => e := by
    by_cases hi : i ∈ m.support
    · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
    · simp [Finsupp.notMem_support_iff.1 hi]
  exact h2.trans (h1.trans hH.1)
/-- 用系数定义 coeffFinsupp_2。 -/ def coeffFinsupp_2 {σ : Type} [Fintype σ] (r : ℕ) (H : MvPolynomial σ ℤ) (g : σ → Fin (r + 1)) : ℤ :=
  H.coeff (Finsupp.equivFunOnFinite.symm fun i => (g i : ℕ))
/-- 证明所列各项基数条件。 -/ theorem mvPolyLeCard_12 (σ : Type) [Fintype σ] (r : ℕ) :
    {H : MvPolynomial σ ℤ | BddDegA r H}.Finite ∧
      {H : MvPolynomial σ ℤ | BddDegA r H}.ncard ≤ arithmeticExplicitInequalities_23 (Fintype.card σ) r := by
  classical
  let t : Finset ((σ → Fin (r + 1)) → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(2 ^ r : ℤ)) (2 ^ r)
  have hmaps : Set.MapsTo (coeffFinsupp_2 r) {H : MvPolynomial σ ℤ | BddDegA r H} (t : Set _) := by
    intro H hH
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro g
    rw [Finset.mem_Icc]
    have h := coeffLeSupport (r := r) hH (Finsupp.equivFunOnFinite.symm fun i => (g i : ℕ))
    have h' : |H.coeff (Finsupp.equivFunOnFinite.symm fun i => (g i : ℕ))| ≤ 2 ^ r := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h
    exact abs_le.1 h'
  have hinj : Set.InjOn (coeffFinsupp_2 r) {H : MvPolynomial σ ℤ | BddDegA r H} := by
    intro H hH H' hHAux he
    ext m
    by_cases hm : ∀ i, m i ≤ r
    · have h := congrFun he fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
      have hm' : (Finsupp.equivFunOnFinite.symm fun i => ((⟨m i, Nat.lt_succ_of_le (hm i)⟩ : Fin (r + 1)) : ℕ)) =
          m := by
        ext i
        simp
      simpa only [coeffFinsupp_2, hm'] using h
    · push Not at hm
      obtain ⟨i, hi⟩ := hm
      have h1 : H.coeff m = 0 := by
        by_contra h
        exact absurd (finsuppNonneg_2 hH h i) (not_le.2 hi)
      have h2 : H'.coeff m = 0 := by
        by_contra h
        exact absurd (finsuppNonneg_2 hHAux h i) (not_le.2 hi)
      rw [h1, h2]
  have hcard : (t : Set ((σ → Fin (r + 1)) → ℤ)).ncard = arithmeticExplicitInequalities_23 (Fintype.card σ) r := by
    rw [Set.ncard_coe_finset]
    simp only [t]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc, Fintype.card_fun, Fintype.card_fin,
      arithmeticExplicitInequalities_23]
    congr 1
    have : (2 : ℤ) ^ r + 1 - -2 ^ r = ((2 ^ (r + 1) + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [this, Int.toNat_natCast]
  refine ⟨Set.Finite.of_injOn hmaps hinj t.finite_toSet, ?_⟩
  rw [← hcard]
  exact Set.ncard_le_ncard_of_injOn _ hmaps hinj t.finite_toSet
/-- 估计 arithmeticExplicitInequalities_23 m r 的上界。 -/ theorem powLePowRightSuccPosLe {m m' : ℕ} (h : m ≤ m') (r : ℕ) : arithmeticExplicitInequalities_23 m r ≤ arithmeticExplicitInequalities_23 m' r :=
  Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.pow_le_pow_right (Nat.succ_pos r) h)
variable {τ ι : Type}
/-- 取值为 sumAlgEquiv ℤ ι τ (rename Sum.swap H)。 -/ def split (H : MvPolynomial (τ ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial τ ℤ) :=
  sumAlgEquiv ℤ ι τ (rename Sum.swap H)
/-- 给出 ((split H).coeff μ).coeff ν 的等价表达式。 -/ theorem coeffEq_370 (H : MvPolynomial (τ ⊕ ι) ℤ) (μ : ι →₀ ℕ) (ν : τ →₀ ℕ) :
    ((split H).coeff μ).coeff ν = H.coeff (ν.sumElim μ) := by
  rw [split, coeff_coeff_sumAlgEquiv_apply_apply_apply, ← Finsupp.mapDomain_swap_sumElim,
    coeff_rename_mapDomain _ Sum.swap_leftInverse.injective]
/-- 证明 H = 0。 -/ theorem hEqZero_8 {H : MvPolynomial (τ ⊕ ι) ℤ} (h : split H = 0) : H = 0 := by
  have h' : rename Sum.swap H = 0 := (sumAlgEquiv ℤ ι τ).injective (by rw [map_zero]; exact h)
  exact rename_injective _ Sum.swap_leftInverse.injective (by rw [h', map_zero])
/-- 证明 ((split H).coeff μ) 满足规模界 r。 -/ theorem boundedDegreeCoeff {r : ℕ} {H : MvPolynomial (τ ⊕ ι) ℤ} (hH : BddDegA r H) (μ : ι →₀ ℕ) :
    BddDegA r ((split H).coeff μ) := by
  classical
  have hinj : ∀ ν₁ ∈ ((split H).coeff μ).support, ∀ ν₂ ∈ ((split H).coeff μ).support,
      ν₁.sumElim μ = ν₂.sumElim μ → ν₁ = ν₂ := by
    intro ν₁ _ ν₂ _ he
    ext t
    simpa using DFunLike.congr_fun he (Sum.inl t)
  constructor
  · rw [totalDegree]
    refine Finset.sup_le fun ν hν => ?_
    have hNeA : H.coeff (ν.sumElim μ) ≠ 0 := by
      rw [← coeffEq_370]
      exact mem_support_iff.1 hν
    have h := le_totalDegree (mem_support_iff.2 hNeA)
    rw [Finsupp.sum_sumElim] at h
    exact le_trans (Nat.le_add_right _ _) (h.trans hH.1)
  · calc ∑ ν ∈ ((split H).coeff μ).support, (((split H).coeff μ).coeff ν).natAbs
        = ∑ ν ∈ ((split H).coeff μ).support, (H.coeff (ν.sumElim μ)).natAbs := by
          simp only [coeffEq_370]
      _ = ∑ m ∈ ((split H).coeff μ).support.image (fun ν => ν.sumElim μ), (H.coeff m).natAbs :=
          (Finset.sum_image (f := fun m => (H.coeff m).natAbs) hinj).symm
      _ ≤ ∑ m ∈ H.support, (H.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hm
          rw [mem_support_iff, ← coeffEq_370]
          exact mem_support_iff.1 hν
      _ ≤ 2 ^ r := hH.2
/-- 证明 (split H).totalDegree ≤ H.totalDegree。 -/ theorem totalDegreeBound_26 (H : MvPolynomial (τ ⊕ ι) ℤ) : (split H).totalDegree ≤ H.totalDegree := by
  rw [totalDegree]
  refine Finset.sup_le fun μ hμ => ?_
  obtain ⟨ν, hν⟩ : ∃ ν, ((split H).coeff μ).coeff ν ≠ 0 := by
    by_contra h
    push Not at h
    exact mem_support_iff.1 hμ (MvPolynomial.ext _ _ fun ν => by simpa using h ν)
  rw [coeffEq_370] at hν
  have h := le_totalDegree (mem_support_iff.2 hν)
  rw [Finsupp.sum_sumElim] at h
  exact le_trans (Nat.le_add_left _ _) h
/-- 证明 (map f p).totalDegree ≤ p.totalDegree。 -/ theorem mvPolyLeTotalDegree {R S σ : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : MvPolynomial σ R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  rw [totalDegree]
  exact Finset.sup_le fun m hm => le_totalDegree (support_map_subset f p hm)
/-- 化简左端为 aeval (Sum.elim ρ x) H。 -/ theorem evalEqAeval_40 {F : Type} [Field F] (ρ : τ → F) (x : ι → F) (H : MvPolynomial (τ ⊕ ι) ℤ) :
    eval x (map (aeval ρ).toRingHom (split H)) = aeval (Sum.elim ρ x) H := by
  have h : ((eval x).comp (map (aeval ρ).toRingHom)).comp
      ((sumAlgEquiv ℤ ι τ).toRingHom.comp (rename Sum.swap).toRingHom) = (aeval (Sum.elim ρ x)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro v
      cases v <;> simp
  exact RingHom.congr_fun h H
/-- 证明 map (aeval ρ).toRingHom (split H) 非零。 -/ theorem aevalNeZero_78 {F : Type} [Field F] {r : ℕ} (ρ : τ → F)
    (hρ : ∀ G : MvPolynomial τ ℤ, BddDegA r G → aeval ρ G = 0 → G = 0) {H : MvPolynomial (τ ⊕ ι) ℤ}
    (hH : BddDegA r H) (h0 : H ≠ 0) : map (aeval ρ).toRingHom (split H) ≠ 0 := by
  intro hz
  refine h0 (hEqZero_8 (MvPolynomial.ext _ _ fun μ => ?_))
  have h := congrArg (fun p => p.coeff μ) hz
  simp only [coeff_map] at h
  rw [hρ _ (boundedDegreeCoeff hH μ) (by simpa using h)]
  simp
end MvPolyBddDegreeCond_13
open MvPolyBddDegreeCond_13 in
/-- 证明条件 MvPolyBddDegreeCond_13。 -/ theorem hcardMvPoly_3 : MvPolyBddDegreeCond_13 := by
  intro k n r F _ ρ T hρ Y hY
  classical
  obtain ⟨hfin, hcard⟩ := mvPolyLeCard_12 (T ⊕ Fin n) r
  let S : Finset (MvPolynomial (T ⊕ Fin n) ℤ) := hfin.toFinset.filter (· ≠ 0)
  have hmem : ∀ H, H ∈ S ↔ BddDegA r H ∧ H ≠ 0 := by
    intro H
    simp [S]
  have hS : S.card ≤ arithmeticExplicitInequalities_23 (k + 1 + n) r := by
    calc S.card ≤ hfin.toFinset.card := Finset.card_filter_le _ _
      _ = {H : MvPolynomial (T ⊕ Fin n) ℤ | BddDegA r H}.ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
      _ ≤ arithmeticExplicitInequalities_23 (Fintype.card (T ⊕ Fin n)) r := hcard
      _ ≤ arithmeticExplicitInequalities_23 (k + 1 + n) r := by
          refine powLePowRightSuccPosLe ?_ r
          rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
          have := T.card_le_univ
          rw [Fintype.card_fin] at this
          omega
  let P : MvPolynomial (Fin n) F := ∏ H ∈ S, map (aeval fun t : T => ρ t).toRingHom (split H)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun H hH =>
    aevalNeZero_78 _ hρ ((hmem H).1 hH).1 ((hmem H).1 hH).2
  have hdegAux : P.totalDegree < Y.card := by
    refine lt_of_le_of_lt ?_ hY
    calc P.totalDegree ≤ ∑ H ∈ S, (map (aeval fun t : T => ρ t).toRingHom (split H)).totalDegree :=
          totalDegree_finsetProd _ _
      _ ≤ ∑ _H ∈ S, r := Finset.sum_le_sum fun H hH =>
          (mvPolyLeTotalDegree _ _).trans ((totalDegreeBound_26 H).trans ((hmem H).1 hH).1.1)
      _ = S.card * r := by simp
      _ ≤ arIneq (k + 1 + n) r := Nat.mul_le_mul_right r hS
  obtain ⟨x, hExpEqTransLe, hx⟩ : ∃ x : Fin n → F, (∀ i, x i ∈ Y) ∧ eval x P ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hP0 (eq_zero_of_eval_zero_at_prod_finset P (fun _ => Y)
      (fun i => (degreeOf_le_totalDegree P i).trans_lt hdegAux) hno)
  refine ⟨x, hExpEqTransLe, fun H hH hz => ?_⟩
  by_contra h0
  simp only [P, map_prod, Finset.prod_ne_zero_iff] at hx
  have h := hx H ((hmem H).2 ⟨hH, h0⟩)
  rw [evalEqAeval_40] at h
  exact h hz
end Arithmetic.SuperellipticCurves.ExplicitInequalities
end
end

/- P.M50107 -/
section
noncomputable section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases.EvalMvPolyCond
open Polynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.SuperellipticCurves.ExplicitInequalities.MvPolyBddDegreeCond_13 MapModByMonicPowEqZeroIffTheory
variable {π S : Type} [Field S] {s : ℕ}
/-- 给出 spec p H 的等价表达式。 -/ theorem specEqMvPoly (p : π → S) (H : MvPolynomial (π ⊕ Fin s) ℤ) :
    spec p H = MvPolynomial.map (MvPolynomial.aeval p).toRingHom (split H) := by
  have h : (spec (s := s) p) = (MvPolynomial.map (MvPolynomial.aeval p).toRingHom).comp
      ((MvPolynomial.sumAlgEquiv ℤ (Fin s) π).toRingHom.comp (MvPolynomial.rename Sum.swap).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [spec]
    · intro v
      cases v <;> simp [spec]
  exact RingHom.congr_fun h H
/-- 证明两组条件等价。 -/ theorem specIffMvPoly_2 (p : π → S) (F : (MvPolynomial (π ⊕ Fin s) ℤ)[X]) :
    F.map (spec p) = 0 ↔ ∀ k μ, MvPolynomial.aeval p ((split (F.coeff k)).coeff μ) = 0 := by
  constructor
  · intro h k μ
    have h1 := congrArg (fun q => (q.coeff k).coeff μ) h
    simpa [specEqMvPoly, MvPolynomial.coeff_map] using h1
  · intro h
    ext k μ
    simpa [specEqMvPoly, MvPolynomial.coeff_map] using h k μ
/-- 选取 κ 等，使所列约束同时成立。 -/ theorem specIffMvPoly (F : (MvPolynomial (π ⊕ Fin s) ℤ)[X]) (r : ℕ) (hF : ∀ k, BddDegA r (F.coeff k)) :
    ∃ (κ : Type) (_ : Fintype κ) (E : κ → MvPolynomial π ℤ), (∀ i, BddDegA r (E i)) ∧
      ∀ (S : Type) [Field S] (p : π → S), F.map (spec p) = 0 ↔ ∀ i, MvPolynomial.aeval p (E i) = 0 := by
  classical
  refine ⟨Σ k : Fin (F.natDegree + 1), (split (F.coeff k)).support, inferInstance,
    fun i => (split (F.coeff i.1)).coeff i.2, fun i => boundedDegreeCoeff (hF _) _, fun S _ p => ?_⟩
  rw [specIffMvPoly_2]
  constructor
  · intro h i
    exact h _ _
  · intro h k μ
    by_cases hk : k ≤ F.natDegree
    · by_cases hμ : μ ∈ (split (F.coeff k)).support
      · exact h ⟨⟨k, Nat.lt_succ_of_le hk⟩, ⟨μ, hμ⟩⟩
      · rw [MvPolynomial.notMem_support_iff.mp hμ, map_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
      simp [split]
end Arithmetic.Variants.TowerComparisons.SubEqCases.EvalMvPolyCond
end
end

/- P.M51921 -/
section
noncomputable section
namespace Arithmetic.SuperellipticCurves.ExplicitInequalities.MvPDen
open MvPolynomial NumberField Arithmetic.SuperellipticCurves
/-- 取值为 T ⊕ Fin n。 -/ abbrev ArithExplicitInequalities_16 (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := T ⊕ Fin n
/-- 用和定义 ArithExplicitInequalities_19。 -/ abbrev ArithExplicitInequalities_19 (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := {b : Fin (k + 1) // b ∉ T} ⊕ (Fin n × Fin (k + 2))
/-- 由 ArithExplicitInequalities_16 构造 OverSpecOpensData。 -/ abbrev OverSpecOpensData (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := ArithExplicitInequalities_16 k n T ⊕ ArithExplicitInequalities_19 k n T
/-- 区分条件成立与否，分段定义 inlInr_91。 -/ def inlInr_91 {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (b : Fin (k + 1)) : OverSpecOpensData k n T :=
  if h : b ∈ T then .inl (.inl ⟨b, h⟩) else .inr (.inl ⟨b, h⟩)
/-- 用多元多项式定义 mvPolyAux_314。 -/ def mvPolyAux_314 {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) : MvPolynomial (OverSpecOpensData k n T) ℤ :=
  Fin.cases 0 (fun j => X (inlInr_91 n T j)) a
/-- 按构造子分别给出 mvPolyAux_606 的值。 -/ def mvPolyAux_606 {k n : ℕ} (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ) :
    ArithExplicitInequalities_19 k n T → MvPolynomial (OverSpecOpensData k n T) ℤ
  | .inl b => rename (inlInr_91 n T) (E b.1)
  | .inr p => X (.inr (.inr p)) - X (.inl (.inr p.1)) + mvPolyAux_314 n T p.2
/-- 按构造子分别给出 inlInr_90 的值。 -/ def inlInr_90 {k n : ℕ} {L : Type} [Field L] (T : Finset (Fin (k + 1))) (ρ : Fin (k + 1) → L)
    (x : Fin n → L) : OverSpecOpensData k n T → L
  | .inl (.inl t) => ρ t
  | .inl (.inr i) => x i
  | .inr (.inl b) => ρ b
  | .inr (.inr p) => x p.1 - aevalEq_13 ρ p.2
/-- 按构造子分别给出 frameAux_18 的值。 -/ def frameAux_18 {k n : ℕ} (T : Finset (Fin (k + 1))) (a : Fin n → Fin (k + 2)) : ArithExplicitInequalities_16 k n T → OverSpecOpensData k n T
  | .inl t => .inl (.inl t)
  | .inr i => .inr (.inr (i, a i))
open Classical in
/-- 区分条件成立与否，分段定义 logIdeal_14。 -/ def logIdeal_14 {k n : ℕ} {L : Type} [Field L] [NumberField L] {T : Finset (Fin (k + 1))}
    (u : ArithExplicitInequalities_16 k n T → L) (w : FinitePlace L) : ℝ :=
  if ∃ s, w (u s) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0
end Arithmetic.SuperellipticCurves.ExplicitInequalities.MvPDen
end
end

/- P.M51708 -/
section
noncomputable section
namespace Arithmetic.SuperellipticCurves.ExplicitInequalities.MvPDen
open MvPolynomial NumberField Height Module Arithmetic.SuperellipticCurves Arithmetic.V.EffectiveForm
/-- 规定所列各项基数条件。 -/ def MvPolyBddDegreeCond_12 : Prop :=
  ∀ (k n s g : ℕ) (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
    (∀ b, BddDegA s (E b)) → s ≤ g → 2 ≤ g →
      Fintype.card (OverSpecOpensData k n T) ≤ (k + 3) * (n + 2) ∧ ∀ i, BddDegA g (mvPolyAux_606 (n := n) T E i)
/-- 要求存在满足所列约束的 v。 -/ def MvPolyTangentCond_3 : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ)
    (ρ : Fin (k + 1) → L) (x : Fin n → L), AevalPderivCond T E ρ → ∃ v, Tangent (mvPolyAux_606 T E) (inlInr_90 T ρ x) v
/-- 给出 matrixDet_3 的计算公式。 -/ def MvPolyTangentCond_2 : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ)
    (ρ : Fin (k + 1) → L) (x : Fin n → L) (v : ArithExplicitInequalities_16 k n T → OverSpecOpensData k n T → L), AevalPderivCond T E ρ →
    Tangent (mvPolyAux_606 T E) (inlInr_90 T ρ x) v → ∀ a : Fin n → Fin (k + 2),
      matrixDet_3 (inlInr_90 T ρ x) v (frameAux_18 T a) = (∏ t : T, (ρ t)⁻¹) * ∏ i, (x i - aevalEq_13 ρ (a i))⁻¹
/-- 估计有限和的上界。 -/ def NumFieldLogHeightCond_14 : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] [NumberField L] (T : Finset (Fin (k + 1))) (ρ : Fin (k + 1) → L)
    (x : Fin n → L), ∑ l, logHeight₁ (inlInr_90 T ρ x l) ≤
      (k + 3) * (n + 1) * (∑ i, logHeight₁ (x i) + logHeightAux_4 ρ) + n * (k + 2) * finrank ℚ L
end Arithmetic.SuperellipticCurves.ExplicitInequalities.MvPDen
end
end

/- P.M38929 -/
section
noncomputable section
namespace Arithmetic.SuperellipticCurves.ExplicitInequalities.MvPDen
open MvPolynomial Arithmetic.SuperellipticCurves Arithmetic.V.EffectiveForm
namespace MvPolyBddDegreeCond_12
/-- 化简左端为 ∑ m ∈ U, (P.coeff m).natAbs。 -/ theorem supportEqCoeff_3 {σ : Type} (P : MvPolynomial σ ℤ) {U : Finset (σ →₀ ℕ)}
    (hU : P.support ⊆ U) : ∑ m ∈ P.support, (P.coeff m).natAbs = ∑ m ∈ U, (P.coeff m).natAbs := by
  refine Finset.sum_subset hU fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
/-- 估计有限和的上界。 -/ theorem supportBound_3 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs ≤
      ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
  classical
  rw [supportEqCoeff_3 (P + Q) (MvPolynomial.support_add (p := P) (q := Q)),
    supportEqCoeff_3 P (Finset.subset_union_left (s₂ := Q.support)),
    supportEqCoeff_3 Q (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have hcoeff : (P + Q).coeff m = P.coeff m + Q.coeff m := by simp
  rw [hcoeff]
  exact Int.natAbs_add_le _ _
/-- 给出有限和的等价表达式。 -/ theorem supportEq_16 {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ m ∈ (-P).support, ((-P).coeff m).natAbs = ∑ m ∈ P.support, (P.coeff m).natAbs := by
  rw [MvPolynomial.support_neg]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_neg, Int.natAbs_neg]
/-- 化简左端为 1。 -/ theorem mvPolyEqOne_6 {σ : Type} (i : σ) :
    ∑ m ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff m).natAbs = 1 := by
  classical
  simp [MvPolynomial.support_X]
/-- 证明 P 满足规模界 g。 -/ theorem boundedDegree {σ : Type} {s g : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA s P) (hsg : s ≤ g) :
    BddDegA g P :=
  ⟨hP.1.trans hsg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hsg)⟩
/-- 证明 (rename f P) 满足规模界 g。 -/ theorem boundedDegreeRename {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (hP : BddDegA g P) : BddDegA g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [coeff_rename_mapDomain f hf]
  exact hP.2
/-- 证明 (inlInr_91 n T) 单射。 -/ theorem injectiveAux_229 {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) : Function.Injective (inlInr_91 n T) := by
  intro b c h
  unfold inlInr_91 at h
  by_cases hb : b ∈ T <;> by_cases hc : c ∈ T <;> simp_all
/-- 归纳得 (mvPolyAux_314 n T a).totalDegree ≤ 1。 -/ theorem totalDegreeLeOne_7 {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) :
    (mvPolyAux_314 n T a).totalDegree ≤ 1 := by
  induction a using Fin.cases with
  | zero => simp [mvPolyAux_314]
  | succ j => simp [mvPolyAux_314, totalDegree_X]
/-- 以 1 作为有限和的上界。 -/ theorem supportLeOne {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) :
    ∑ m ∈ (mvPolyAux_314 n T a).support, ((mvPolyAux_314 n T a).coeff m).natAbs ≤ 1 := by
  induction a using Fin.cases with
  | zero => simp [mvPolyAux_314]
  | succ j => simp only [mvPolyAux_314, Fin.cases_succ]; rw [mvPolyEqOne_6]
/-- 证明总次数与系数绝对值之和的界。 -/ theorem boundedDegreeInr {k n g : ℕ} (T : Finset (Fin (k + 1))) (p : Fin n × Fin (k + 2)) (hg : 2 ≤ g) :
    BddDegA g (X (.inr (.inr p)) - X (.inl (.inr p.1)) + mvPolyAux_314 n T p.2 : MvPolynomial (OverSpecOpensData k n T) ℤ) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
    · rw [totalDegree_X]; omega
    · rw [totalDegree_X]; omega
    · exact (totalDegreeLeOne_7 n T p.2).trans (by omega)
  · have hpowA : 4 ≤ 2 ^ g := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
    rw [sub_eq_add_neg]
    refine (supportBound_3 _ _).trans ?_
    refine le_trans (Nat.add_le_add_right (supportBound_3 _ _) _) ?_
    rw [supportEq_16, mvPolyEqOne_6, mvPolyEqOne_6]
    have := supportLeOne n T p.2
    omega
/-- 估计 Fintype.card (OverSpecOpensData k n T) 的上界。 -/ theorem cardLeAdd_31 (k n : ℕ) (T : Finset (Fin (k + 1))) : Fintype.card (OverSpecOpensData k n T) ≤ (k + 3) * (n + 2) := by
  have hT : Fintype.card T ≤ k + 1 := by
    simpa using T.card_le_univ
  have hcompl : Fintype.card {b : Fin (k + 1) // b ∉ T} ≤ k + 1 := by
    exact (Fintype.card_subtype_le _).trans (by simp)
  simp only [OverSpecOpensData, ArithExplicitInequalities_16, ArithExplicitInequalities_19, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith
end MvPolyBddDegreeCond_12
open MvPolyBddDegreeCond_12 in
/-- 证明条件 MvPolyBddDegreeCond_12。 -/ theorem boundedDegree_38 : MvPolyBddDegreeCond_12 := by
  intro k n s g T E hE hsg hg
  refine ⟨cardLeAdd_31 k n T, fun i => ?_⟩
  rcases i with b | p
  · exact boundedDegreeRename (injectiveAux_229 n T) (boundedDegree (hE b.1) hsg)
  · exact boundedDegreeInr T p hg
end Arithmetic.SuperellipticCurves.ExplicitInequalities.MvPDen
end
end

/- P.M16869 -/
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.RationalPointAux
open Arithmetic.modularCard (varLocalHeight logDiscr)
/-- 用代入值定义 specialize。 -/ def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) : MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f
/-- 要求存在 𝒳 使 𝒳 ≤ smDep p _ K 1 k。 -/ def SubmodDenCond (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type} (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (MatCoeffCarrier K n (α ⊕ β)), 𝒳 ≤ smDep p _ K 1 k ∧ 𝒳 ≤ smDep p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ smDep p (fun _ : α ⊕ β => n) K 1 k, aevalEqInl p K n den ^ E * (Q - aevalEqInl_2 p K n u ^ a * B) ∈
      sm15 p K n k (rel p K n den num) * smDep p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      aevalEqInl p K n den ^ E * grpOver p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ sm15 p K n k (rel p K n den num)) * smDep p _ K 1 k
/-- 要求存在 m 等，使所列约束同时成立。 -/ def MvPDen (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type} (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → MatCoeffCarrier K n (α ⊕ β)) (A : Fin m → MatCoeffCarrier K n α) (h : MvPolynomial σ K),
    (∀ i, P i ∈ smDep p _ K τ γ ∧ P i ∈ smDep p _ K 1 k ∧ R i ∈ smDep p _ K 1 k ∧ A i ∈ smDep p _ K 1 k ∧
      EvalCond p K n den num (P i - aevalEqInl_2 p K n u * R i)) ∧ h ≠ 0 ∧ h.IsHomogeneous κ ∧
    EvalCond p K n den num (aevalEqInl p K n den * grpOver p _ K (rename (fun s => Sum.inl (e s)) h) -
      ∑ i, pull p K n .inl (A i) * P i)
/-- 要求存在满足条件的自然数 t。 -/ def PrimeCharPCond_175 : Prop := ∀ n N : ℕ, 0 < n → ∃ t : ℕ, ∀ k κ a : ℕ, ∃ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → aevalEqInl p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  MvPDen p K n den num e u τ γ κ k → SubmodDenCond p K n den num e u τ (a * γ + t₀ * t) a a κ E k'
/-- 汇集 discr、small 等数据。 -/ structure NumFieldDenMvPolyCofData {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : ℤ) :
    Prop where
  discr : logDiscr F ≤ ρ * J
  small : ∀ g, varLocalHeight (c g) ≤ ρ * J
  size : ∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ k
  denNeZero : derivationAux_2 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, derivationAux_2 c (z ∘ .inl) den * z (.inr l) = derivationAux_2 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ intHt M ≤ k * J
/-- 要求存在 H 使 H ≠ 0。 -/ def MvPolyIsHomogCond_5 {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧ (∀ a, varLocalHeight (H.coeff a) ≤ r) ∧ eval y H = 0
/-- 要求存在满足所列约束的 ρ。 -/ def BirationalData : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumFieldDenMvPolyCofData den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ a * intHt (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResGeo.PFC p),
      aevalEqInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      SubmodDenCond p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    MvPolyIsHomogCond_5 κ (r * J) fun i => z (.inl (e i))
/-- 要求存在满足所列约束的 ρ。 -/ def DenMvPolyCond_15 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d κ : ℕ), 0 < n → 0 < k →
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumFieldDenMvPolyCofData den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤ intHt (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResGeo.PFC p),
      MvPDen p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    MvPolyIsHomogCond_5 κ (r * J) fun i => z (.inl (e i))
/-- 要求存在满足所列约束的 ρ。 -/ def NumFieldFinrankCond_129 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k → ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    logDiscr F ≤ ρ * J → (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, varLocalHeight ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (intHt (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → intHt M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResGeo.PFC p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, grpOver p _ _ (X (u j, i))) ^ g j) s,
        ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0
/-- 要求存在满足条件的自然数 k。 -/ def PrimeSubmodCond_4 : Prop := ∀ (d a c : ℕ) (G : Fin d → ℕ), ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (n : ℕ)
  (I : Submodule K (MatCoeffCarrier K n ι)) (g : MatCoeffCarrier K n ι) (h ℓ t w v : Fin d → MatCoeffCarrier K n ι), g ∈ smDep p _ K 1 c →
  (∀ i, h i ∈ smDep p _ K 1 c ∧ ℓ i ∈ smDep p _ K 1 c ∧ t i ∈ smDep p _ K 1 c ∧ w i ∈ smDep p _ K 1 c ∧ v i ∈ smDep p _ K 1 c ∧
    ℓ i - (t i * h i + w i * v i) ∈ I) →
  let F : ℕ → MatCoeffCarrier K n ι := fun j => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a
  ∀ j : Fin d, F (j + 1) ∈ smDep p _ K 1 k ∧
    F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F j}) * smDep p _ K 1 k
/-- 要求存在满足条件的实数 C。 -/ def NumFieldFinrankCond_202 : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, varLocalHeight (y i) ≤ Y) → L + Y + C * logDiscr F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, varLocalHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      varLocalHeight (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * logDiscr F ∧
      varLocalHeight (t b) ≤ 2 * Real.log w ∧ varLocalHeight (v b i) ≤ 2 * Real.log w
/-- 要求存在满足条件的自然数 N。 -/ def MvPolyTotalDegreeCond_37 : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ), ∃ N : ℕ,
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ N) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ g, varLocalHeight (c g) ≤ L) →
    (∀ a, varLocalHeight ((specialize c f).coeff a) ≤ N * L) ∧ ∀ x : α → 𝓞 F, (∀ l, varLocalHeight (x l) ≤ L) → varLocalHeight (derivationAux_2 c x f) ≤ N * L
/-- 要求存在 u 使 u ≠ 0。 -/ def NumFieldIdealCond : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, |Real.log (w (u : F)) - t w| ≤ 2 * finrank ℚ F * logDiscr F
/-- 要求存在满足条件的实数 C。 -/ def NumFieldFinrankCond_126 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (x : 𝓞 F) (m : ℤ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ varLocalHeight y ≤ intHt m + C * logDiscr F
/-- 要求存在 N 等，使所列约束同时成立。 -/ def NumFieldLogCond_2 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ varLocalHeight (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)
/-- 规定 1 ≤ logDiscr F 等条件。 -/ def NumFieldMaxCond : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ logDiscr F ∧ ∀ x y : 𝓞 F,
  varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y ∧ varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 ∧ varLocalHeight (-x) = varLocalHeight x ∧ 0 ≤ varLocalHeight x ∧
  (y ≠ 0 → varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y) ∧ ht (x : F) ≤ varLocalHeight x ∧
  intHt (Algebra.norm ℤ x) ≤ finrank ℚ F * varLocalHeight x ∧
  (x ≠ 0 → intHt (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (varLocalHeight x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧ ∀ n : ℤ, varLocalHeight (n : 𝓞 F) = intHt n
/-- 要求存在 u 使 u ≠ 0。 -/ def NumFieldIdealCond_15 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, (∀ w, 0 < t w) → (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (logDiscr F) * t w
/-- 用α定义 ArithCarrier_2。 -/ abbrev ArithCarrier_2 (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool
/-- 按构造子分别给出 mvPolyAux_28 的值。 -/ def mvPolyAux_28 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α)
    (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (ArithCarrier_2 α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))
/-- 要求存在满足条件的自然数 c₀。 -/ def PrimeCharPCond_33 : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : ArithCarrier_2 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, SubmodDenCond p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : Pt p (ArithCarrier_2 α β μ × Fin d) K,
      (∀ Q ∈ null (ι := ArithCarrier_2 α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C) (fun l => aevalId p (fun _ : ArithCarrier_2 α β μ × Fin d => n) K (l, q.2))
          (mvPolyAux_28 (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, grpOver p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else G (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0
/-- 要求存在满足条件的自然数 N。 -/ def NumRk10 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), logDiscr F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ varLocalHeight (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ varLocalHeight (w f s i) ≤ ν) ∧
      (∀ f, varLocalHeight (y f) ≤ ν' ∧ varLocalHeight (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ varLocalHeight U ≤ N * J ∧ M ≠ 0 ∧
      varLocalHeight M ≤ N * logDiscr F ∧ varLocalHeight μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + infinitePlaceMult_2 β a b ≤ intHt (Algebra.norm ℤ U) + N * logDiscr F
/-- 取值为 Option ι ⊕ φ × Fin 4 ⊕ Fin 2。 -/ abbrev LeadInlCarrier (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2
/-- 取值为 Option (φ × Bool × ζ)。 -/ abbrev InrInlCarrier (ζ φ : Type) : Type := Option (φ × Bool × ζ)
/-- 由 inr 构造 polynomialMvPoly_5。 -/ def LeadInlCarrier.polynomialMvPoly_5 {ι φ : Type} (f : φ) (s : Bool) : LeadInlCarrier ι φ := .inr (.inl (f, if s then 1 else 0))
/-- 取值为 .inl (o.map .inl)。 -/ def LeadInlCarrier.isOfFinOrderEqValEq {σ ν φ : Type} (o : Option σ) : LeadInlCarrier (σ ⊕ ν) φ := .inl (o.map .inl)
open Classical in
/-- 用有限和定义 inrInl_2。 -/ def inrInl_2 {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : LeadInlCarrier ι φ → R) (D : R) (β : φ → R) (j : Fin 4)
    (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (LeadInlCarrier.polynomialMvPoly_5 f s) ^ A * D * ∏ f' ∈ Finset.univ.erase f, β f'
/-- 规定所列各项导子条件。 -/ def XEqGetCond {γ ι ζ φ : Type} [Fintype φ] (𝒜 : UniformlyEncardCond γ ι ζ φ) (A e : ℕ) (den cof : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (num : InrInlCarrier ζ φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R),
    (IsUnit (derivationAux_2 c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → evalDerivation c t Θ 𝒜.W = 0 →
      let D := derivationAux_2 c t 𝒜.D
      let β := fun f => evalDerivation c t Θ (𝒜.β f)
      (IsUnit (derivationAux_2 c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧ (∀ f, IsUnit (β f)) ∧
        (∀ f s, IsUnit (x (LeadInlCarrier.polynomialMvPoly_5 f s))) ∧ (∀ j, IsUnit (x (.inr (.inr j)))) ∧
        IsUnit (inrInl_2 A x D β 2 true)) ∧
      derivationAux_2 c' x den * x (.inl none) ^ e * ∏ f, β f =
        derivationAux_2 c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) * inrInl_2 A x D β 2 true ∧
      (IsUnit (derivationAux_2 c' x den) → ∀ w : InrInlCarrier ζ φ → R, (∀ l, derivationAux_2 c' x den * w l = derivationAux_2 c' x (num l)) ↔
        (∀ f s i, D * w (some (f, s, i)) = x (LeadInlCarrier.polynomialMvPoly_5 f s) * evalDerivation c t Θ (𝒜.z f i)) ∧
        x (.inr (.inr 1)) * inrInl_2 A x D β 2 true =
          x (.inr (.inr 0)) * (inrInl_2 A x D β 3 false + w none * inrInl_2 A x D β 2 true))
/-- 要求存在 den 等，使所列约束同时成立。 -/ def NatDegreeDenCond : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : UniformlyEncardCond γ ι ζ φ) (A e : ℕ), 𝒜.W.natDegree = 1 →
  ∃ den cof num, XEqGetCond 𝒜 A e den cof num
/-- 要求存在满足条件的自然数 k'。 -/ def DenCofCond : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (n k e : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 → XEqGetCond 𝒜 (n * k) e den cof num →
  ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (ResGeo.PFC p))
    (c : γ → WittVector p (ResGeo.PFC p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → MatCoeffCarrier (ResGeo.PFC p) n σ) (R : Fin m → φ → MatCoeffCarrier (ResGeo.PFC p) n ζ)
      (h : MvPolynomial σ (ResGeo.PFC p)), h ≠ 0 → h.totalDegree ≤ e → grpOver p _ _ h = ∑ i, A i * Q i →
    (∀ i, A i ∈ smDep p _ _ 1 k ∧ ∀ f, R i f ∈ smDep p _ _ 1 k ∧ 𝒜.FpDual p n c f (Q i) (R i f)) →
    ∀ (τ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (LeadInlCarrier.polynomialMvPoly_5 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ k', MvPDen p _ n (specialize c' den) (fun l => specialize c' (num l)) LeadInlCarrier.isOfFinOrderEqValEq (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''
/-- 规定条件 NumFieldFinrankCond_129。 -/ def BirationalDataCond_4 : Prop := NumFieldMaxCond → ArithCond_64 → NumFieldFinrankCond_129
/-- 规定条件 PrimeCharPCond_33。 -/ def BirationalDataCond_2 : Prop := BallEtaleSizedIteratesData → PrimeSubmodCond_4 → PrimeCharPCond_33
/-- 规定条件 BirationalData。 -/ def BirationalDataCond_3 : Prop :=
  NumFieldMaxCond → NumFieldFinrankCond_129 → PrimeCharPCond_33 → NumFieldFinrankCond_202 → MvPolyTotalDegreeCond_37 → NumFieldIdealCond → BirationalData
/-- 规定条件 PrimeCharPCond_175。 -/ def BirationalDataCond_7 : Prop := BallEtaleSizedIteratesData → PrimeCharPCond_175
/-- 规定条件 DenMvPolyCond_15。 -/ def BirationalDataCond_6 : Prop := NumFieldMaxCond → PrimeCharPCond_175 → MvPolyTotalDegreeCond_37 → BirationalData → DenMvPolyCond_15
/-- 规定条件 NumRk10。 -/ def SubmodMatrixCoreCond_5 : Prop := NumFieldMaxCond → NumFieldIdealCond → NumFieldFinrankCond_126 → NumFieldLogCond_2 → NumRk10
/-- 规定条件 DenCofCond。 -/ def SubmodMatrixCoreCond_7 : Prop := BallEtaleSizedIteratesData → MvPolyTotalDegreeCond_37 → DenCofCond
/-- 规定条件 IdealMvPolyCond_21 (· = 1)。 -/ def SubmodMatrixCoreCond_2 : Prop := NumFieldMaxCond → DenMvPolyCond_15 → NumRk10 → NatDegreeDenCond → DenCofCond → NumFieldLogCond_2 →
  MvPolyTotalDegreeCond_37 → IdealMvPolyCond_21 (· = 1)
/-- 规定所列各项总次数条件。 -/ def SubmodMatrixCoreCond_3 : Prop := NumFieldMaxCond → (NumFieldIdealCond_15 → NumFieldIdealCond) ∧ MvPolyTotalDegreeCond_37 ∧ NumFieldLogCond_2
/-- 规定 NumFieldFinrankCond_126 的适用条件。 -/ def SubmodMatrixCoreCond_6 : Prop := NumFieldMaxCond → submoduleMatrix.Core.AddSubgroupMatrixCond_5 → NumFieldFinrankCond_126 ∧ NumFieldFinrankCond_202
/-- 证明条件 LiftCountCond_2。 -/ theorem maxBound_32 (hGGIndepHspanHsize : BallEtaleSizedIteratesData) (main : BirationalDataCond_7) (lattice : submoduleMatrix.Core.AddSubgroupMatrixCond_5) (bGt : NumFieldMaxCond)
    (cofAux : NumFieldIdealCond_15) (integers : SubmodMatrixCoreCond_3) (flowAux_2 : SubmodMatrixCoreCond_6) (wide : BirationalDataCond_4)
    (algebraicIndependentGtIdeal : PrimeSubmodCond_4) (algebra : BirationalDataCond_2) (filter2 : BirationalDataCond_3) (trueGt : BirationalDataCond_6) (merge : SubmodMatrixCoreCond_5)
    (matrixCard : NatDegreeDenCond) (input : SubmodMatrixCoreCond_7) (sumNeClosedBall : SubmodMatrixCoreCond_2) : LiftCountCond_2 := fun maxAux_9 =>
  let ⟨finrankCastPos, bound, denominator⟩ := integers bGt
  let ⟨residue, short⟩ := flowAux_2 bGt lattice
  sumNeClosedBall bGt (trueGt bGt (main hGGIndepHspanHsize) bound
      (filter2 bGt (wide bGt maxAux_9) (algebra hGGIndepHspanHsize algebraicIndependentGtIdeal) short bound (finrankCastPos cofAux)))
    (merge bGt (finrankCastPos cofAux) residue denominator) matrixCard (input hGGIndepHspanHsize bound) denominator bound
end Arithmetic.V.DegreeOneTransfer
end
end

/- P.M27428 -/
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open NumberField Module
variable {K : Type} [Field K] [NumberField K]
/-- 证明 w x 非负。 -/ private lemma valueNonneg_70 (w : FinitePlace K) (x : K) : 0 ≤ w x := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]; exact norm_nonneg _
/-- 证明 w (r : K) ≤ 1。 -/ private lemma oneBound_9 (w : FinitePlace K) (r : 𝓞 K) : w (r : K) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one K w.maximalIdeal r
/-- 证明 w (y : K) ≤ max (w a) (w c) ^ n。 -/ private lemma maxBound_21 (w : FinitePlace K) (a c : 𝓞 K) :
    ∀ (n : ℕ) (y : 𝓞 K), y ∈ (Ideal.span {a, c}) ^ n → w (y : K) ≤ max (w a) (w c) ^ n := by
  intro n
  induction n with
  | zero => intro y _; simpa using oneBound_9 w y
  | succ n ih =>
    intro y hy
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on (C := fun (y : 𝓞 K) => w (y : K) ≤ max (w a) (w c) ^ (n + 1)) hy ?_ ?_
    · intro x hx z hz
      obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hz
      have h1 := ih x hx
      have h2 : w ((r • a + s • c : 𝓞 K) : K) ≤ max (w a) (w c) := by
        have e : ((r • a + s • c : 𝓞 K) : K) = (r : K) * a + (s : K) * c := by
          simp [smul_eq_mul]
        rw [e]
        refine (FinitePlace.add_le w _ _).trans (max_le_max ?_ ?_)
        · rw [map_mul]; exact mul_le_of_le_one_left (valueNonneg_70 w _) (oneBound_9 w r)
        · rw [map_mul]; exact mul_le_of_le_one_left (valueNonneg_70 w _) (oneBound_9 w s)
      have e2 : ((x * (r • a + s • c) : 𝓞 K) : K) = (x : K) * ((r • a + s • c : 𝓞 K) : K) := by
        push_cast; ring
      rw [e2, map_mul, pow_succ]
      exact mul_le_mul h1 h2 (valueNonneg_70 w _) (pow_nonneg (le_max_of_le_left (valueNonneg_70 w _)) _)
    · intro x z hx hz
      have e : ((x + z : 𝓞 K) : K) = (x : K) + z := by push_cast; ring
      rw [e]
      exact (FinitePlace.add_le w _ _).trans (max_le hx hz)
/-- 选取 n 使 0 < n。 -/ private lemma powEqIdeal (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : 𝓞 K, I ^ n = Ideal.span {g} := by
  have hI' : I ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hI
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), Fintype.card_pos, ?_⟩
  have h1 : ClassGroup.mk0 (⟨I, hI'⟩ ^ Fintype.card (ClassGroup (𝓞 K))) = 1 := by
    rw [map_pow]; exact pow_card_eq_one
  have e : (⟨I, hI'⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ Fintype.card (ClassGroup (𝓞 K)) =
      ⟨I ^ Fintype.card (ClassGroup (𝓞 K)), pow_mem hI' _⟩ := Subtype.ext (by simp)
  rw [e, ClassGroup.mk0_eq_one_iff] at h1
  obtain ⟨g, hg⟩ := h1
  exact ⟨g, hg⟩
/-- 由反对称性得 max (w a) (w c) ^ n = w (g : K)。 -/ private lemma maxEq_217 (w : FinitePlace K) (a c g : 𝓞 K) (n : ℕ)
    (hg : (Ideal.span {a, c}) ^ n = Ideal.span {g}) : max (w a) (w c) ^ n = w (g : K) := by
  apply le_antisymm
  · have key : ∀ y : 𝓞 K, y ∈ Ideal.span {a, c} → w (y : K) ^ n ≤ w (g : K) := by
      intro y hy
      have hm : y ^ n ∈ Ideal.span {g} := hg ▸ Ideal.pow_mem_pow hy n
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hm
      have e : (s : K) * g = (y : K) ^ n := by exact_mod_cast congrArg (fun t : 𝓞 K => (t : K)) hs
      rw [← map_pow, ← e, map_mul]
      exact mul_le_of_le_one_left (valueNonneg_70 w _) (oneBound_9 w s)
    rcases le_total (w a) (w c) with h | h
    · rw [max_eq_right h]; exact key c (Ideal.subset_span (by simp))
    · rw [max_eq_left h]; exact key a (Ideal.subset_span (by simp))
  · exact maxBound_21 w a c n g (hg ▸ Ideal.mem_span_singleton_self g)
/-- 化简左端为 |((Algebra.norm ℤ c : ℤ) : ℝ)|。 -/ private lemma finitePlaceEq_17 (a c : 𝓞 K) (hc : c ≠ 0) :
    (∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1) * (Ideal.absNorm (Ideal.span {a, c}) : ℝ) =
      |((Algebra.norm ℤ c : ℤ) : ℝ)| := by
  set I : Ideal (𝓞 K) := Ideal.span {a, c} with hIdef
  have hCEq_3 : c ∈ I := Ideal.subset_span (by simp)
  have hI : I ≠ ⊥ := by
    intro h; rw [h, Ideal.mem_bot] at hCEq_3; exact hc hCEq_3
  obtain ⟨n, hn, g, hg⟩ := powEqIdeal I hI
  have hg0 : g ≠ 0 := by
    intro h0
    have hm : c ^ n ∈ Ideal.span {g} := hg ▸ Ideal.pow_mem_pow hCEq_3 n
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hm
    exact hc (pow_eq_zero_iff hn.ne' |>.mp hm)
  have hcKImpl : (c : K) ≠ 0 := by exact_mod_cast hc
  have hToNatEq : (g : K) ≠ 0 := by exact_mod_cast hg0
  have hy : (g : K) / (c : K) ^ n ≠ 0 := div_ne_zero hToNatEq (pow_ne_zero _ hcKImpl)
  have hw : ∀ w : FinitePlace K, max (w ((a : K) / c)) 1 ^ n = w ((g : K) / (c : K) ^ n) := by
    intro w
    have hwc : 0 < w (c : K) := lt_of_le_of_ne (valueNonneg_70 w _) (fun h => by
      have h1 : w ((c : K) * (c : K)⁻¹) = 1 := by rw [mul_inv_cancel₀ hcKImpl, map_one]
      rw [map_mul, ← h, zero_mul] at h1; exact zero_ne_one h1)
    have e1 : max (w ((a : K) / c)) 1 = max (w a) (w c) / w c := by
      rw [map_div₀, ← max_div_div_right hwc.le, div_self hwc.ne']
    rw [e1, div_pow, maxEq_217 w a c g n hg, map_div₀, map_pow]
  have hfin : Function.HasFiniteMulSupport (fun w : FinitePlace K => max (w ((a : K) / c)) 1) := by
    have hs := FinitePlace.hasFiniteMulSupport hy
    refine Set.Finite.subset hs ?_
    intro w hw1
    simp only [Function.mem_mulSupport] at hw1 ⊢
    rw [← hw w]
    have h1 : 1 < max (w ((a : K) / c)) 1 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hw1)
    exact (one_lt_pow₀ h1 hn.ne').ne'
  have hP : (∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1) ^ n =
      ((|(Algebra.norm ℚ ((g : K) / (c : K) ^ n))|⁻¹ : ℚ) : ℝ) := by
    rw [finprod_pow hfin, ← FinitePlace.prod_eq_inv_abs_norm hy]
    exact finprod_congr hw
  have hN : ((Ideal.absNorm I : ℕ) : ℝ) ^ n = |((Algebra.norm ℤ g : ℤ) : ℝ)| := by
    rw [← Nat.cast_pow, ← map_pow, hg, Ideal.absNorm_span_singleton]
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hNBound_5 : ((Algebra.norm ℤ c : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hc)
  have hUnivGtGood_2 : ((Algebra.norm ℤ g : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hg0)
  have hNormNeNormNeZeroIff_3 : ((Algebra.norm ℤ c : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (Algebra.norm_ne_zero_iff.mpr hc)
  have hgq : Algebra.norm ℚ (g : K) = ((Algebra.norm ℤ g : ℤ) : ℚ) := (Algebra.coe_norm_int g).symm
  have hcqImpl : Algebra.norm ℚ (c : K) = ((Algebra.norm ℤ c : ℤ) : ℚ) := (Algebra.coe_norm_int c).symm
  have hq : Algebra.norm ℚ ((g : K) / (c : K) ^ n) =
      ((Algebra.norm ℤ g : ℤ) : ℚ) / ((Algebra.norm ℤ c : ℤ) : ℚ) ^ n := by
    rw [eq_div_iff (pow_ne_zero _ hNormNeNormNeZeroIff_3), ← hgq, ← hcqImpl, ← map_pow (Algebra.norm ℚ) (c : K) n, ← map_mul,
      div_mul_cancel₀ _ (pow_ne_zero _ hcKImpl)]
  rw [hq] at hP
  push_cast at hP
  have hSumMemRange : 0 ≤ ∏ᶠ w : FinitePlace K, max (w ((a : K) / c)) 1 :=
    finprod_nonneg (fun w => le_trans zero_le_one (le_max_right _ _))
  refine (pow_left_inj₀ (mul_nonneg hSumMemRange (Nat.cast_nonneg _)) (abs_nonneg _) hn.ne').mp ?_
  rw [mul_pow, hP, hN, abs_div, abs_pow]
  field_simp
/-- 选取 n 使 0 < n。 -/ theorem logPos_9 (x : K) :
    ∃ n : ℕ, 0 < n ∧ (∃ y : 𝓞 K, (y : K) = n * x) ∧ Real.log n ≤ finrank ℚ K * AbcStatement.ht x ∧
      ∀ w : InfinitePlace K, Real.log (max 1 (w x)) ≤ finrank ℚ K * AbcStatement.ht x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hb0Aux : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hxe : algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b = (a : K) / (b : K) := rfl
  rw [hxe]
  set I : Ideal (𝓞 K) := Ideal.span {a, b} with hIdef
  have hbIImpl : b ∈ I := Ideal.subset_span (by simp)
  have haI : a ∈ I := Ideal.subset_span (by simp)
  obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem I).2 hbIImpl)
  have hB0 : Ideal.absNorm B ≠ 0 := by
    intro h
    rw [Ideal.absNorm_eq_zero_iff] at h
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hB
    exact hb0Aux hB
  have hI0 : Ideal.absNorm I ≠ 0 := by
    intro h
    rw [Ideal.absNorm_eq_zero_iff] at h
    rw [h, Ideal.mem_bot] at hbIImpl
    exact hb0Aux hbIImpl
  have hfin : (∏ᶠ w : FinitePlace K, max (w ((a : K) / b)) 1) = (Ideal.absNorm B : ℝ) := by
    have h1 := finitePlaceEq_17 a b hb0Aux
    have h2 : |((Algebra.norm ℤ b : ℤ) : ℝ)| = (Ideal.absNorm I : ℝ) * (Ideal.absNorm B : ℝ) := by
      rw [← Nat.cast_mul, ← map_mul, ← hB, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
    rw [h2, mul_comm (Ideal.absNorm I : ℝ)] at h1
    exact mul_right_cancel₀ (by exact_mod_cast hI0) h1
  have hpos : ∀ v : InfinitePlace K, 0 < max (v ((a : K) / b)) 1 ^ v.mult :=
    fun v => pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _
  have hinf : 0 < ∏ v : InfinitePlace K, max (v ((a : K) / b)) 1 ^ v.mult :=
    Finset.prod_pos fun v _ => hpos v
  have hLogEq_63 : Real.log (∏ v : InfinitePlace K, max (v ((a : K) / b)) 1 ^ v.mult) =
      ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 (v ((a : K) / b))) := by
    rw [Real.log_prod (fun v _ => (hpos v).ne')]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Real.log_pow, max_comm]
  have hB' : (0 : ℝ) < Ideal.absNorm B := by exact_mod_cast Nat.pos_of_ne_zero hB0
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hRkE : (finrank ℚ K : ℝ) * AbcStatement.ht ((a : K) / b) =
      ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 (v ((a : K) / b))) +
        Real.log (Ideal.absNorm B : ℝ) := by
    have e1 : (finrank ℚ K : ℝ) * AbcStatement.ht ((a : K) / b) = Height.logHeight₁ ((a : K) / b) := by
      unfold AbcStatement.ht; field_simp
    rw [e1, Height.logHeight₁_eq_log_mulHeight₁, NumberField.mulHeight₁_eq, hfin, Real.log_mul hinf.ne' hB'.ne',
      hLogEq_63]
  have hS0 : 0 ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 (v ((a : K) / b))) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hlB : 0 ≤ Real.log (Ideal.absNorm B : ℝ) := Real.log_natCast_nonneg _
  refine ⟨Ideal.absNorm B, Nat.pos_of_ne_zero hB0, ?_, by linarith, fun w => ?_⟩
  · have hmem : (Ideal.absNorm B : 𝓞 K) * a ∈ Ideal.span {b} := by
      rw [hB, mul_comm I B]
      exact Ideal.mul_mem_mul (Ideal.absNorm_mem B) haI
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨y, ?_⟩
    have e := congrArg (algebraMap (𝓞 K) K) hy
    rw [map_mul, map_mul, map_natCast] at e
    change (y : K) * (b : K) = (Ideal.absNorm B : K) * (a : K) at e
    have hValueEqZero_18 : (b : K) ≠ 0 := by exact_mod_cast hb0Aux
    field_simp
    linear_combination e
  · have h1 : (w.mult : ℝ) * Real.log (max 1 (w ((a : K) / b))) ≤
        ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 (v ((a : K) / b))) :=
      Finset.single_le_sum (f := fun v : InfinitePlace K => (v.mult : ℝ) * Real.log (max 1 (v ((a : K) / b))))
        (fun v _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))) (Finset.mem_univ w)
    have h2 : Real.log (max 1 (w ((a : K) / b))) ≤ (w.mult : ℝ) * Real.log (max 1 (w ((a : K) / b))) :=
      le_mul_of_one_le_left (Real.log_nonneg (le_max_left _ _)) InfinitePlace.one_le_mult
    linarith
end Arithmetic.V.DegreeOneTransfer
end
end

/- P.M33114 -/
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.SpanMulSpanPosLogApplyTheory
open NumberField Module AbcStatement Height
variable {F : Type} [Field F] [NumberField F]
/-- 证明 Real.log (v x) ≤ logHeight₁ x。 -/ theorem logLeLogHeight_7 (v : InfinitePlace F) (x : F) : Real.log (v x) ≤ logHeight₁ x := by
  classical
  rw [NumberField.logHeight₁_eq]
  have h0 : Real.log (v x) ≤ Real.posLog (v x) := by
    rw [Real.posLog_apply]; exact le_max_right _ _
  have h1 : Real.posLog (v x) ≤ v.mult * Real.posLog (v x) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h2 : (v.mult : ℝ) * Real.posLog (v x) ≤ ∑ v' : InfinitePlace F, v'.mult * Real.posLog (v' x) :=
    Finset.single_le_sum (f := fun v' : InfinitePlace F => (v'.mult : ℝ) * Real.posLog (v' x))
      (fun v' _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ v)
  have h3 : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w x) := finsum_nonneg fun _ => Real.posLog_nonneg
  linarith
/-- 证明 v x ≤ Real.exp (finrank ℚ F * ht x)。 -/ theorem expBound_73 (v : InfinitePlace F) (x : F) : v x ≤ Real.exp (finrank ℚ F * ht x) := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have he : (finrank ℚ F : ℝ) * ht x = logHeight₁ x := by
    unfold ht; field_simp
  rw [he]
  rcases (apply_nonneg v x).eq_or_lt with h | h
  · rw [← h]; exact (Real.exp_pos _).le
  · calc v x = Real.exp (Real.log (v x)) := (Real.exp_log h).symm
      _ ≤ _ := Real.exp_le_exp.mpr (logLeLogHeight_7 v x)
/-- 估计 v x⁻¹ 的上界。 -/ theorem expBound_47 (v : InfinitePlace F) (x : F) : v x⁻¹ ≤ Real.exp (finrank ℚ F * ht x) := by
  have h : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]
  simpa [h] using expBound_73 v x⁻¹
/-- 选取满足所列约束的 S。 -/ theorem valuationEqFinrank {ι : Type} [Finite ι] (x : ι → F) (hx : ∀ i, x i ≠ 0) :
    ∃ S : Finset (FinitePlace F), ∀ w ∉ S, ∀ i, w (x i) = 1 := by
  have hfin : (⋃ i, Function.mulSupport fun w : FinitePlace F => w (x i)).Finite :=
    Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (hx i)
  refine ⟨hfin.toFinset, fun w hw i => ?_⟩
  by_contra h
  exact hw (hfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i, h⟩))
/-- 化简左端为 0。 -/ theorem infinitePlaceEqZero_7 {x : F} (hx : x ≠ 0) (S : Finset (FinitePlace F)) (hS : ∀ w ∉ S, w x = 1) :
    ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ w ∈ S, Real.log (w x) = 0 := by
  have h := NumberField.prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun w hw => by
      by_contra h'; exact hw (hS w h'))] at h
  have hpi : ∀ v : InfinitePlace F, 0 < v x := fun v => InfinitePlace.pos_iff.mpr hx
  have hpf : ∀ w : FinitePlace F, 0 < w x := fun w => FinitePlace.pos_iff.mpr hx
  have h' := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (hpi v).ne')
    (Finset.prod_ne_zero_iff.mpr fun w _ => (hpf w).ne'),
    Real.log_prod (fun v _ => pow_ne_zero _ (hpi v).ne'), Real.log_prod (fun w _ => (hpf w).ne')] at h'
  simpa [Real.log_pow] using h'
/-- 证明 w (x : F) ≤ 1。 -/ theorem oneBound_9 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal w) x
/-- 给出对数的等价表达式。 -/ theorem logEq_33 {ι : Type} [Finite ι] (x : ι → 𝓞 F) (i₀ : ι) (h₀ : x i₀ ≠ 0)
    (S : Finset (FinitePlace F)) (hS : ∀ w ∉ S, w (x i₀ : F) = 1) :
    Real.log (Ideal.absNorm (Ideal.span (Set.range x))) = - ∑ w ∈ S, Real.log (⨆ i, w (x i : F)) := by
  have : Nonempty ι := ⟨i₀⟩
  have hx : x ≠ 0 := fun h => h₀ (by simp [h])
  have h := NumberField.absNorm_mul_finprod_finitePlace_eq_one hx
  have hFinitePlace_7 : ∀ w : FinitePlace F, w (x i₀ : F) ≤ ⨆ i, w (x i : F) := fun w =>
    le_ciSup (f := fun i => w (x i : F)) (Set.finite_range fun i => w (x i : F)).bddAbove i₀
  have hFinitePlace_8 : ∀ w : FinitePlace F, (⨆ i, w (x i : F)) ≤ 1 := fun w =>
    ciSup_le fun i => oneBound_9 w (x i)
  have hFinitePlace_5 : ∀ w : FinitePlace F, 0 < ⨆ i, w (x i : F) := fun w =>
    lt_of_lt_of_le (FinitePlace.pos_iff.mpr (by exact_mod_cast h₀)) (hFinitePlace_7 w)
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun w hw => by
      by_contra h'
      have h1 := hFinitePlace_7 w
      rw [hS w h'] at h1
      exact hw (le_antisymm (hFinitePlace_8 w) h1))] at h
  have hN : (Ideal.absNorm (Ideal.span (Set.range x)) : ℝ) = (∏ w ∈ S, ⨆ i, w (x i : F))⁻¹ :=
    eq_inv_of_mul_eq_one_left h
  rw [hN, Real.log_inv, Real.log_prod (fun w _ => (hFinitePlace_5 w).ne')]
/-- 证明两侧 span 的值相同。 -/ theorem idealEq_37 {R ι : Type} [CommRing R] (a b : R) (u v : ι → R)
    (h : ∀ j, a * u j = b * v j) :
    Ideal.span {a} * Ideal.span (Set.range u) = Ideal.span {b} * Ideal.span (Set.range v) := by
  rw [Ideal.span_mul_span', Ideal.span_mul_span']
  congr 1
  ext r
  simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro ⟨_, rfl, _, ⟨j, rfl⟩, rfl⟩; exact ⟨b, rfl, v j, ⟨j, rfl⟩, (h j).symm⟩
  · rintro ⟨_, rfl, _, ⟨j, rfl⟩, rfl⟩; exact ⟨a, rfl, u j, ⟨j, rfl⟩, h j⟩
end Arithmetic.V.DegreeOneTransfer.SpanMulSpanPosLogApplyTheory
end
end

/- P.M84101 -/
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.BotMulMemSpanSingletonMulTheory
open NumberField Module AbcStatement Height
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Arithmetic.V.DegreeOneTransfer.SpanMulSpanPosLogApplyTheory
variable {F : Type} [Field F] [NumberField F]
/-- 证明 v (x : F) ≤ Real.exp (varLocalHeight x)。 -/ theorem expBound_36 (hH : NumFieldMaxCond) (v : InfinitePlace F) (x : 𝓞 F) :
    v (x : F) ≤ Real.exp (varLocalHeight x) := by
  obtain ⟨-, h⟩ := hH F
  obtain ⟨-, -, -, h0, -, -, -, -, h8Aux, -⟩ := h x x
  exact (h8Aux (varLocalHeight x) h0).mp le_rfl v
/-- 证明 varLocalHeight x 非负。 -/ theorem valueNonneg_133 (hH : NumFieldMaxCond) (x : 𝓞 F) : 0 ≤ varLocalHeight x := by
  obtain ⟨-, h⟩ := hH F
  obtain ⟨-, -, -, h0, -⟩ := h x x
  exact h0
/-- 证明 varLocalHeight x ≤ L。 -/ theorem lBound_7 (hH : NumFieldMaxCond) (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp L) : varLocalHeight x ≤ L := by
  obtain ⟨-, h'⟩ := hH F
  obtain ⟨-, -, -, -, -, -, -, -, h8Aux, -⟩ := h' x x
  exact (h8Aux L hL).mpr h
/-- 给出 intHt (Algebra.norm ℤ x) 的等价表达式。 -/ theorem normEqInfinitePlace_2 (hH : NumFieldMaxCond) {x : 𝓞 F} (hx : x ≠ 0) :
    intHt (Algebra.norm ℤ x) = ∑ v : InfinitePlace F, v.mult * Real.log (v (x : F)) := by
  obtain ⟨-, h⟩ := hH F
  obtain ⟨-, -, -, -, -, -, -, h7, -⟩ := h x x
  exact h7 hx
/-- 估计 intHt (Algebra.norm ℤ x) 的上界。 -/ theorem normLeFinrank (hH : NumFieldMaxCond) (x : 𝓞 F) : intHt (Algebra.norm ℤ x) ≤ finrank ℚ F * varLocalHeight x := by
  obtain ⟨-, h⟩ := hH F
  obtain ⟨-, -, -, -, -, -, h6Aux, -⟩ := h x x
  exact h6Aux
/-- 证明 varLocalHeight (n : 𝓞 F) = intHt n。 -/ theorem arithmeticEqLog (hH : NumFieldMaxCond) (n : ℤ) : varLocalHeight (n : 𝓞 F) = intHt n := by
  obtain ⟨-, h⟩ := hH F
  obtain ⟨-, -, -, -, -, -, -, -, -, h9Aux⟩ := h 0 0
  exact h9Aux n
/-- 证明 Real.exp (t - δ) ≤ v u 等条件。 -/ theorem expBound_72 {v : InfinitePlace F} {u : F} (hu : u ≠ 0) {t δ : ℝ}
    (h : |Real.log (v u) - t| ≤ δ) : Real.exp (t - δ) ≤ v u ∧ v u ≤ Real.exp (t + δ) := by
  have hp : 0 < v u := InfinitePlace.pos_iff.mpr hu
  have h' := abs_le.mp h
  constructor
  · calc Real.exp (t - δ) ≤ Real.exp (Real.log (v u)) := Real.exp_le_exp.mpr (by linarith)
      _ = v u := Real.exp_log hp
  · calc v u = Real.exp (Real.log (v u)) := (Real.exp_log hp).symm
      _ ≤ Real.exp (t + δ) := Real.exp_le_exp.mpr (by linarith)
/-- 化简左端为 intHt (Algebra.norm ℤ x)。 -/ theorem logEqNorm {x : 𝓞 F} (hx : x ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {x})) = intHt (Algebra.norm ℤ x) := by
  have hs : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hN : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  rw [Ideal.absNorm_span_singleton] at hN ⊢
  have h0 : Algebra.norm ℤ x ≠ 0 := fun h => hN (by rw [h]; rfl)
  have hc : (((Algebra.norm ℤ x).natAbs : ℕ) : ℝ) = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
  unfold intHt
  rw [hc, max_eq_right h1]
/-- 选取 I 使 I ≠ ⊥。 -/ theorem idealEq_18 (hH : NumFieldMaxCond) (hCD : NumFieldLogCond_2) {ζ : Type} [Fintype ζ]
    (z : ζ → F) :
    ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧ Real.log (Ideal.absNorm I) ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) ∧
      ∀ n ∈ I, ∃ m : Option ζ → 𝓞 F, m none = n ∧ (∀ i, (m (some i) : F) = n * z i) ∧
        Ideal.absNorm (Ideal.span (Set.range m)) * Ideal.absNorm I = Ideal.absNorm (Ideal.span {n}) := by
  classical
  obtain ⟨D, y, hD0, hLogEqMulNonneg_4, hy⟩ := hCD F ζ z
  set Do : 𝓞 F := ((D : ℤ) : 𝓞 F) with hIsOpenEqIsOpenBall
  have hDF : ((Do : 𝓞 F) : F) = (D : F) := by simp [hIsOpenEqIsOpenBall]
  have hNeDistinct_2 : (D : F) ≠ 0 := by exact_mod_cast hD0.ne'
  have hUnfoldEq_14 : Do ≠ 0 := fun h => hNeDistinct_2 (by rw [← hDF, h]; simp)
  let c : Option ζ → 𝓞 F := fun o => Option.elim o Do y
  set 𝔠 := Ideal.span (Set.range c) with hMulRightApply
  have hle : Ideal.span {Do} ≤ 𝔠 :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨none, rfl⟩)
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr hle
  have hs0 : Ideal.span {Do} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hI0 : I ≠ ⊥ := by rintro rfl; exact hs0 (by rw [hI, Ideal.mul_bot])
  have hIdealDistinct_9 : Ideal.absNorm 𝔠 ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; intro h; exact hs0 (by rw [hI, h, Ideal.bot_mul])
  have hIdealDistinct_3 : Ideal.absNorm I ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have hIdealEqPosOfNeZero_2 : Ideal.absNorm I ≤ Ideal.absNorm (Ideal.span {Do}) := by
    rw [hI, map_mul]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hIdealDistinct_9)
  refine ⟨I, hI0, ?_, ?_⟩
  · have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD0
    have hlpAux : intHt (D : ℤ) = Real.log D := by
      unfold intHt; rw [max_eq_right (by rw [Int.cast_natCast, abs_of_nonneg (by positivity)]; exact hD1)]
      rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    have h1 : Real.log (Ideal.absNorm I) ≤ Real.log (Ideal.absNorm (Ideal.span {Do})) :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hIdealDistinct_3) (by exact_mod_cast hIdealEqPosOfNeZero_2)
    rw [logEqNorm                   hUnfoldEq_14] at h1
    have h2 := normLeFinrank hH Do
    rw [hIsOpenEqIsOpenBall, arithmeticEqLog hH, hlpAux] at h2
    have hd0Aux : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    calc Real.log (Ideal.absNorm I) ≤ finrank ℚ F * Real.log D := h1.trans h2
      _ ≤ finrank ℚ F * (finrank ℚ F * ∑ i, ht (z i)) := mul_le_mul_of_nonneg_left hLogEqMulNonneg_4 hd0Aux
      _ = (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) := by ring
  · intro n hn
    have hmem : ∀ i, Do ∣ n * y i := fun i => by
      have : n * y i ∈ Ideal.span {Do} := by
        rw [hI, mul_comm]; exact Ideal.mul_mem_mul hn (Ideal.subset_span ⟨some i, rfl⟩)
      exact Ideal.mem_span_singleton.mp this
    choose e he using hmem
    let m : Option ζ → 𝓞 F := fun o => Option.elim o n e
    refine ⟨m, rfl, fun i => ?_, ?_⟩
    · have h1 : (n : F) * (y i : F) = (Do : F) * (e i : F) := by exact_mod_cast he i
      rw [(hy i).1, hDF] at h1
      apply mul_left_cancel₀ hNeDistinct_2
      change (D : F) * (e i : F) = (D : F) * ((n : F) * z i)
      rw [← h1]; ring
    · have hspanA := idealEq_37 Do n m c (fun o => by
        cases o with
        | none => exact mul_comm _ _
        | some i => exact (he i).symm)
      have h2 := congrArg Ideal.absNorm hspanA
      rw [map_mul, map_mul, hI, map_mul] at h2
      rw [← hMulRightApply] at h2
      have h3 : Ideal.absNorm 𝔠 * (Ideal.absNorm (Ideal.span (Set.range m)) * Ideal.absNorm I) =
          Ideal.absNorm 𝔠 * Ideal.absNorm (Ideal.span {n}) := by
        rw [mul_comm (Ideal.absNorm 𝔠) (Ideal.absNorm (Ideal.span {n})), ← h2]; ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hIdealDistinct_9) h3
/-- 选取 mvPEqDet 使 mvPEqDet ≠ ⊥。 -/ theorem idealEq_21 {φ : Type} [Fintype φ] (L₀ : 𝓞 F) (L : φ → 𝓞 F) (h₀ : L₀ ≠ 0) :
    ∃ mvPEqDet : Ideal (𝓞 F), mvPEqDet ≠ ⊥ ∧
      Ideal.absNorm (Ideal.span (Set.range fun o : Option φ => Option.elim o L₀ L)) * Ideal.absNorm mvPEqDet
        = Ideal.absNorm (Ideal.span {L₀}) ∧
      ∀ U ∈ mvPEqDet, U ≠ 0 → ∃ (M : ℕ) (g : φ → 𝓞 F) (μ : 𝓞 F), 0 < M ∧
        M * Ideal.absNorm mvPEqDet = Ideal.absNorm (Ideal.span {U}) ∧
        (M : 𝓞 F) * L₀ = U * (∑ f, g f * L f + μ * L₀) := by
  classical
  set x : Option φ → 𝓞 F := fun o => Option.elim o L₀ L with hx
  set gg := Ideal.span (Set.range x) with hgg
  have hle : Ideal.span {L₀} ≤ gg :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨none, rfl⟩)
  obtain ⟨mvPEqDet, hIdealGtElim⟩ := Ideal.dvd_iff_le.mpr hle
  have hs0 : Ideal.span {L₀} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  refine ⟨mvPEqDet, fun h => hs0 (by rw [hIdealGtElim, h, Ideal.mul_bot]), by rw [hIdealGtElim, map_mul], fun U hU hU0Aux => ?_⟩
  obtain ⟨mm, hmm⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hU)
  have hIdealDistinct_4 : Ideal.span {U} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hMmNeIdeal : mm ≠ ⊥ := fun h => hIdealDistinct_4 (by rw [hmm, h, Ideal.mul_bot])
  have hIdeal11 : ((Ideal.absNorm mm : ℕ) : 𝓞 F) ∈ mm := Ideal.absNorm_mem mm
  have hmem : ((Ideal.absNorm mm : ℕ) : 𝓞 F) * L₀ ∈ Ideal.span {U} * gg := by
    have : Ideal.span {U} * gg = mm * Ideal.span {L₀} := by rw [hmm, hIdealGtElim]; ring
    rw [this]; exact Ideal.mul_mem_mul hIdeal11 (Ideal.mem_span_singleton_self L₀)
  obtain ⟨zzA, hzzImpl, hIdealMemSpanSingletonMul⟩ := Ideal.mem_span_singleton_mul.mp hmem
  obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 F)).mp hzzImpl
  refine ⟨Ideal.absNorm mm, fun f => cc (some f), cc none,
    Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]), by rw [hmm, map_mul, mul_comm], ?_⟩
  rw [← hIdealMemSpanSingletonMul, ← hcc, Fintype.sum_option]
  simp only [hx, Option.elim, smul_eq_mul]
  ring
end Arithmetic.V.DegreeOneTransfer.BotMulMemSpanSingletonMulTheory
end
end

/- P.M08193 -/
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.HnGeCiSupConstTheory
open NumberField Module AbcStatement Height
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Arithmetic.V.DegreeOneTransfer.SpanMulSpanPosLogApplyTheory Arithmetic.V.DegreeOneTransfer.BotMulMemSpanSingletonMulTheory
variable {F : Type} [Field F] [NumberField F]
/-- 证明 Real.exp c / 2 ≤ v (∑ f, t f)。 -/ theorem expLeSum {φ : Type} [Fintype φ] (v : InfinitePlace F) (t : φ → F) (f₀ : φ) (c : ℝ)
    (h0 : Real.exp c ≤ v (t f₀)) (h1 : ∀ f ≠ f₀, v (t f) ≤ Real.exp c / (2 * Fintype.card φ)) :
    Real.exp c / 2 ≤ v (∑ f, t f) := by
  classical
  have : Nonempty φ := ⟨f₀⟩
  have hcard : (0 : ℝ) < Fintype.card φ := by exact_mod_cast Fintype.card_pos
  set R := ∑ f ∈ Finset.univ.erase f₀, t f with hR
  have hsplit : ∑ f, t f = t f₀ + R := (Finset.add_sum_erase _ _ (Finset.mem_univ f₀)).symm
  have htriAux : v (t f₀) ≤ v (∑ f, t f) + v R := by
    have e : t f₀ = ∑ f, t f + -R := by rw [hsplit]; ring
    calc v (t f₀) = v.1 (∑ f, t f + -R) := by rw [InfinitePlace.coe_apply, ← e]
      _ ≤ v.1 (∑ f, t f) + v.1 (-R) := v.1.add_le _ _
      _ = v (∑ f, t f) + v R := by rw [AbsoluteValue.map_neg]; rfl
  have fac189 : v R ≤ Real.exp c / 2 := by
    calc v R = v.1 (∑ f ∈ Finset.univ.erase f₀, t f) := rfl
      _ ≤ ∑ f ∈ Finset.univ.erase f₀, v.1 (t f) := v.1.sum_le _ _
      _ ≤ ∑ f ∈ Finset.univ.erase f₀, Real.exp c / (2 * Fintype.card φ) :=
          Finset.sum_le_sum fun f hf => h1 f (Finset.ne_of_mem_erase hf)
      _ ≤ ∑ f : φ, Real.exp c / (2 * Fintype.card φ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
      _ = Real.exp c / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  linarith
/-- 以 Real.log (Ideal.absNorm mvPEqDet) 作为有限和的上界。 -/ theorem infinitePlaceLeLog_2 {ζ φ : Type} [Fintype ζ] [Fintype φ] (A : ℕ) (z : φ → ζ → F)
    (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ)
    (hzb : ∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) (hβ : ∀ f, β f ≠ 0) (Θ E : F) (hΘ : Θ ≠ 0)
    (hE : E ≠ 0) (n' : φ → 𝓞 F) (hn' : ∀ f, n' f ≠ 0) (m : φ → Option ζ → 𝓞 F)
    (hm0 : ∀ f, m f none = n' f) (hm : ∀ f i, (m f (some i) : F) = n' f * z f i)
    (L₀ : 𝓞 F) (L : φ → 𝓞 F) (hnGe : (L₀ : F) = E * Θ) (hL : ∀ f, (L f : F) = E * n' f ^ A / β f)
    (mvPEqDet : Ideal (𝓞 F))
    (hIdealGtElim : Ideal.absNorm (Ideal.span (Set.range fun o : Option φ => Option.elim o L₀ L)) *
      Ideal.absNorm mvPEqDet = Ideal.absNorm (Ideal.span {L₀})) :
    ∑ v : InfinitePlace F, v.mult * (Real.log (v Θ) + Real.log (v (β (a v)))) + infinitePlaceMult_2 β a b
      - A * ∑ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      Real.log (Ideal.absNorm mvPEqDet) := by
  classical
  have hFrameEqHn : ∀ f, (n' f : F) ≠ 0 := fun f h => hn' f (by exact_mod_cast h)
  have hValueNonneg_87 : L₀ ≠ 0 := fun h => mul_ne_zero hE hΘ (by rw [← hnGe, h]; simp)
  obtain ⟨S1, hS1⟩ := valuationEqFinrank β hβ
  obtain ⟨S2Impl, hS2⟩ := valuationEqFinrank (fun f => (n' f : F)) hFrameEqHn
  obtain ⟨NumFieldIndepCondCond, frameAux_2⟩ := valuationEqFinrank (fun _ : Unit => Θ) (fun _ => hΘ)
  obtain ⟨mvPolyAux_18, mvPolyAux_11⟩ := valuationEqFinrank (fun _ : Unit => E) (fun _ => hE)
  set S := S1 ∪ S2Impl ∪ NumFieldIndepCondCond ∪ mvPolyAux_18 with hS
  have hTautoEq : ∀ w ∉ S, ∀ f, w (β f) = 1 := fun w hw => hS1 w (by simp [hS] at hw; tauto)
  have hSn : ∀ w ∉ S, ∀ f, w (n' f : F) = 1 := fun w hw => hS2 w (by simp [hS] at hw; tauto)
  have hTautoEq_2 : ∀ w ∉ S, w Θ = 1 := fun w hw => frameAux_2 w (by simp [hS] at hw; tauto) ()
  have hSE : ∀ w ∉ S, w E = 1 := fun w hw => mvPolyAux_11 w (by simp [hS] at hw; tauto) ()
  have hMapMulEq_3 : ∀ w ∉ S, w (L₀ : F) = 1 := fun w hw => by rw [hnGe, map_mul, hSE w hw, hTautoEq_2 w hw, one_mul]
  have hFinitePlaceEq_8 : ∀ w : FinitePlace F, 0 < w Θ := fun w => FinitePlace.pos_iff.mpr hΘ
  have pE : ∀ w : FinitePlace F, 0 < w E := fun w => FinitePlace.pos_iff.mpr hE
  have pβ : ∀ (w : FinitePlace F) f, 0 < w (β f) := fun w f => FinitePlace.pos_iff.mpr (hβ f)
  have existsIsUnitFactorial_2 : ∀ (w : FinitePlace F) f, 0 < w (n' f : F) := fun w f => FinitePlace.pos_iff.mpr (hFrameEqHn f)
  set x : Option φ → 𝓞 F := fun o => Option.elim o L₀ L with hx
  have hgg := logEq_33 x none hValueNonneg_87 S hMapMulEq_3
  have hLogEqEq := logEq_33 (fun _ : Unit => L₀) () hValueNonneg_87 S hMapMulEq_3
  rw [Set.range_const] at hLogEqEq
  simp only [ciSup_const] at hLogEqEq
  have hmn : ∀ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) =
      - ∑ w ∈ S, Real.log (⨆ j, w (m f j : F)) := fun f =>
    logEq_33 (m f) none (by rw [hm0]; exact hn' f) S (fun w hw => by rw [hm0]; exact hSn w hw f)
  have hIdealDistinct_5 : Ideal.absNorm (Ideal.span (Set.range x)) ≠ 0 := by
    intro h; rw [h, zero_mul] at hIdealGtElim
    have : Ideal.span {L₀} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    exact this (Ideal.absNorm_eq_zero_iff.mp hIdealGtElim.symm)
  have hLogEqLogNonneg_43 : Ideal.absNorm mvPEqDet ≠ 0 := by
    intro h; rw [h, mul_zero] at hIdealGtElim
    have : Ideal.span {L₀} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    exact this (Ideal.absNorm_eq_zero_iff.mp hIdealGtElim.symm)
  have diffExp : Real.log (Ideal.absNorm mvPEqDet) =
      Real.log (Ideal.absNorm (Ideal.span {L₀})) - Real.log (Ideal.absNorm (Ideal.span (Set.range x))) := by
    rw [← hIdealGtElim]; push_cast
    rw [Real.log_mul (by exact_mod_cast hIdealDistinct_5) (by exact_mod_cast hLogEqLogNonneg_43)]; ring
  have lieAux_7 : ∀ (w : FinitePlace F) f, 0 < w (L f : F) := fun w f => by
    rw [hL]
    exact FinitePlace.pos_iff.mpr (div_ne_zero (mul_ne_zero hE (pow_ne_zero _ (hFrameEqHn f))) (hβ f))
  have hFinitePlace_7 : ∀ w : FinitePlace F, w (L (b w) : F) ≤ ⨆ o, w (x o : F) := fun w =>
    le_ciSup (f := fun o => w (x o : F)) (Set.finite_range fun o => w (x o : F)).bddAbove (some (b w))
  have hstepA : ∀ w : FinitePlace F, Real.log (w (L (b w) : F)) - Real.log (w (L₀ : F)) =
      A * Real.log (w (n' (b w) : F)) - Real.log (w (β (b w))) - Real.log (w Θ) := fun w => by
    rw [hL, hnGe, map_div₀, map_mul, map_mul, map_pow,
      Real.log_div (mul_pos (pE w) (pow_pos (existsIsUnitFactorial_2 w _) _)).ne' (pβ w _).ne',
      Real.log_mul (pE w).ne' (pow_pos (existsIsUnitFactorial_2 w _) _).ne', Real.log_mul (pE w).ne' (hFinitePlaceEq_8 w).ne', Real.log_pow]
    ring
  have hFinitePlace_14 : ∀ w : FinitePlace F, (⨆ j, w (m (b w) j : F)) = w (n' (b w) : F) := fun w => by
    apply le_antisymm
    · apply ciSup_le
      intro j
      cases j with
      | none => rw [hm0]
      | some i => rw [hm, map_mul]; exact mul_le_of_le_one_right (existsIsUnitFactorial_2 w _).le (hzb w i)
    · have h := le_ciSup (f := fun j => w (m (b w) j : F))
        (Set.finite_range fun j => w (m (b w) j : F)).bddAbove none
      simpa [hm0] using h
  have hLogEq_57 : ∀ (w : FinitePlace F) f, Real.log (⨆ j, w (m f j : F)) ≤ 0 := fun w f =>
    Real.log_nonpos ((apply_nonneg w _).trans (le_ciSup (f := fun j => w (m f j : F))
        (Set.finite_range fun j => w (m f j : F)).bddAbove none))
      (ciSup_le fun j => oneBound_9 w (m f j))
  have hn_ge : ∀ w : FinitePlace F, ∑ f, Real.log (⨆ j, w (m f j : F)) ≤ Real.log (w (n' (b w) : F)) :=
    fun w => by
      rw [← hFinitePlace_14 w]
      have h := Finset.single_le_sum (f := fun f => -Real.log (⨆ j, w (m f j : F)))
        (fun f _ => neg_nonneg.mpr (hLogEq_57 w f)) (Finset.mem_univ (b w))
      simp only [Finset.sum_neg_distrib] at h
      linarith
  have hSBound_6 := infinitePlaceEqZero_7 hΘ S hTautoEq_2
  have horder : infinitePlaceMult_2 β a b =
      -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ w ∈ S, Real.log (w (β (b w)))) := by
    unfold infinitePlaceMult_2
    congr 2
    apply finsum_eq_sum_of_support_subset
    intro w hw
    rw [Finset.mem_coe]
    by_contra h
    exact (Function.mem_support.mp hw) (by rw [hTautoEq w h (b w), Real.log_one])
  have hmainA : ∑ w ∈ S, (A * Real.log (w (n' (b w) : F)) - Real.log (w (β (b w))) - Real.log (w Θ)) ≤
      Real.log (Ideal.absNorm mvPEqDet) := by
    rw [diffExp, hgg, hLogEqEq]
    have h1 : ∀ w ∈ S, A * Real.log (w (n' (b w) : F)) - Real.log (w (β (b w))) - Real.log (w Θ) ≤
        Real.log (⨆ o, w (x o : F)) - Real.log (w (L₀ : F)) := fun w _ => by
      rw [← hstepA w]
      have h := Real.log_le_log (lieAux_7 w (b w)) (hFinitePlace_7 w)
      linarith
    calc _ ≤ ∑ w ∈ S, (Real.log (⨆ o, w (x o : F)) - Real.log (w (L₀ : F))) := Finset.sum_le_sum h1
      _ = _ := by rw [Finset.sum_sub_distrib]; ring
  have hnS : -(∑ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f))))) ≤
      ∑ w ∈ S, Real.log (w (n' (b w) : F)) := by
    simp only [hmn]
    rw [Finset.sum_neg_distrib, neg_neg, Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => hn_ge w
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have e1 : ∑ v : InfinitePlace F, v.mult * (Real.log (v Θ) + Real.log (v (β (a v)))) =
      ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) + ∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) := by
    rw [← Finset.sum_add_distrib]; congr 1; ext v; ring
  have e2 : ∑ w ∈ S, (A * Real.log (w (n' (b w) : F)) - Real.log (w (β (b w))) - Real.log (w Θ)) =
      A * ∑ w ∈ S, Real.log (w (n' (b w) : F)) - ∑ w ∈ S, Real.log (w (β (b w))) -
        ∑ w ∈ S, Real.log (w Θ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [horder]
  nlinarith [hmainA, e1, e2, hSBound_6, mul_le_mul_of_nonneg_left hnS hA]
end Arithmetic.V.DegreeOneTransfer.HnGeCiSupConstTheory
end
end

/- P.M30125 -/
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.LogInvLogDivTheory
open NumberField Module AbcStatement Height
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Arithmetic.V.DegreeOneTransfer.SpanMulSpanPosLogApplyTheory Arithmetic.V.DegreeOneTransfer.BotMulMemSpanSingletonMulTheory Arithmetic.V.DegreeOneTransfer.HnGeCiSupConstTheory
variable {F : Type} [Field F] [NumberField F]
/-- 化简左端为 finrank ℚ F * X。 -/ theorem infinitePlaceEqFinrank_2 (X : ℝ) : ∑ v : InfinitePlace F, (v.mult : ℝ) * X = finrank ℚ F * X := by
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
/-- 选取 u 使 u ≠ 0。 -/ theorem uNeInfinitePlace_2 (hP : NumFieldIdealCond) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (t : InfinitePlace F → ℝ)
    (ht : Real.log (Ideal.absNorm I) ≤ ∑ v, v.mult * t v) :
    ∃ u ∈ I, u ≠ 0 ∧ ∀ v : InfinitePlace F, Real.exp (t v - 2 * finrank ℚ F * logDiscr F) ≤ v (u : F) ∧
      v (u : F) ≤ Real.exp (t v + 2 * finrank ℚ F * logDiscr F) := by
  obtain ⟨u, hu, hu0, hb⟩ := hP F I hI t ht
  have hValueEqZero_27 : (u : F) ≠ 0 := by exact_mod_cast hu0
  exact ⟨u, hu, hu0, fun v => expBound_72 hValueEqZero_27 (hb v)⟩
/-- 证明 0 < v (∑ f, y f * n f ^ A / β f) 等条件。 -/ theorem logPos_17 {φ : Type} [Fintype φ] (A : ℕ) (y n β : φ → F) (v : InfinitePlace F) (f₀ : φ)
    (Y T δ B : ℝ) (hβ : ∀ f, β f ≠ 0)
    (hy0 : Real.exp (Y - δ) ≤ v (y f₀)) (hn0Aux : Real.exp (T - δ) ≤ v (n f₀))
    (hy : ∀ f ≠ f₀, v (y f) ≤ Real.exp δ) (hn : ∀ f, v (n f) ≤ Real.exp (T + δ))
    (hB : ∀ f, v (β f) ≤ Real.exp B) (hBi : ∀ f, v (β f)⁻¹ ≤ Real.exp B)
    (hY : Y = 2 * δ + 2 * A * δ + 2 * B + Real.log (2 * Fintype.card φ)) :
    0 < v (∑ f, y f * n f ^ A / β f) ∧ Y - δ + A * (T - δ) - Real.log 2 ≤
      Real.log (v (∑ f, y f * n f ^ A / β f)) + Real.log (v (β f₀)) := by
  have : Nonempty φ := ⟨f₀⟩
  have hcard : (0 : ℝ) < Fintype.card φ := by exact_mod_cast Fintype.card_pos
  have pβ : ∀ f, 0 < v (β f) := fun f => InfinitePlace.pos_iff.mpr (hβ f)
  set c := Y - δ + A * (T - δ) + Real.log (v (β f₀))⁻¹ with hc
  have hExpEq_50 : Real.exp c = Real.exp (Y - δ) * Real.exp (T - δ) ^ A * (v (β f₀))⁻¹ := by
    rw [hc, Real.exp_add, Real.exp_add, Real.exp_log (inv_pos.mpr (pβ f₀)), Real.exp_nat_mul]
  have htermA : ∀ f, v (y f * n f ^ A / β f) = v (y f) * v (n f) ^ A * (v (β f))⁻¹ := fun f => by
    rw [map_div₀, map_mul, map_pow, div_eq_mul_inv]
  have h0 : Real.exp c ≤ v (y f₀ * n f₀ ^ A / β f₀) := by
    rw [hExpEq_50, htermA]
    have h1 : Real.exp (T - δ) ^ A ≤ v (n f₀) ^ A := pow_le_pow_left₀ (Real.exp_pos _).le hn0Aux A
    have h2 : 0 ≤ (v (β f₀))⁻¹ := (inv_pos.mpr (pβ f₀)).le
    gcongr
  have h1 : ∀ f ≠ f₀, v (y f * n f ^ A / β f) ≤ Real.exp c / (2 * Fintype.card φ) := fun f hf => by
    have hupAux : v (y f * n f ^ A / β f) ≤ Real.exp (δ + A * (T + δ) + B) := by
      rw [htermA, Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      have e1 : v (n f) ^ A ≤ Real.exp (T + δ) ^ A := pow_le_pow_left₀ (apply_nonneg _ _) (hn f) A
      have e2 : (v (β f))⁻¹ ≤ Real.exp B := by rw [← map_inv₀]; exact hBi f
      have e3A := hy f hf
      gcongr
    have hlowAux : Real.exp (δ + A * (T + δ) + B) ≤ Real.exp c / (2 * Fintype.card φ) := by
      have filter54 : Real.exp (-B) ≤ (v (β f₀))⁻¹ := by
        rw [Real.exp_neg]; exact inv_anti₀ (pβ f₀) (hB f₀)
      have e : Real.exp (δ + A * (T + δ) + B) * (2 * Fintype.card φ) =
          Real.exp (Y - δ) * Real.exp (T - δ) ^ A * Real.exp (-B) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_log (by positivity : (0 : ℝ) < 2 * Fintype.card φ), ← Real.exp_add]
        congr 1; rw [hY]; ring
      rw [le_div_iff₀ (by positivity), e, hExpEq_50]
      gcongr
    exact hupAux.trans hlowAux
  have hsum := expLeSum v (fun f => y f * n f ^ A / β f) f₀ c h0 h1
  have hpos : 0 < Real.exp c / 2 := by positivity
  have diffExp := Real.log_le_log hpos hsum
  rw [Real.log_div (Real.exp_pos c).ne' two_ne_zero, Real.log_exp] at diffExp
  have hli : Real.log (v (β f₀))⁻¹ = - Real.log (v (β f₀)) := Real.log_inv _
  rw [hc, hli] at diffExp
  exact ⟨hpos.trans_le hsum, by linarith⟩
end Arithmetic.V.DegreeOneTransfer.LogInvLogDivTheory
end
end

/- P.M93010 -/
section
noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open NumberField Module Arithmetic.modularCard Arithmetic.F AbcStatement
/-- 证明 ht (x : F) ≤ varLocalHeight x。 -/ theorem oneNeZeroHspanLe {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ht (x : F) ≤ varLocalHeight x := by
  have h := finrankCastPos_2 F x 1 one_ne_zero
  have hspanA : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  have hN : logNorm (1 : 𝓞 F) = 0 := by simp [logNorm]
  rw [hspanA, Ideal.absNorm_top, hN] at h
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  rw [h1, div_one] at h
  simp only [Nat.cast_one, Real.log_one, add_zero, zero_add] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * varLocalHeight x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold varLocalHeight
    exact Real.log_le_log (by positivity) (max_le_max le_rfl (houseBound_14 w _))
  rw [← Finset.sum_mul, infinitePlaceEqFinrank_4] at hle
  have : (finrank ℚ F : ℝ) * ht (x : F) ≤ finrank ℚ F * varLocalHeight x := h ▸ hle
  exact le_of_mul_le_mul_left this hd
/-- 证明 intHt (Algebra.norm ℤ x) = logNorm x。 -/ theorem normEqNormFinrank {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0) :
    intHt (Algebra.norm ℤ x) = logNorm x := by
  unfold intHt logNorm
  rw [max_eq_right (NormEqProdEmbeddingsHxyTheory.absNormBound x hx)]
/-- 证明条件 NumFieldMaxCond。 -/ theorem finrankFinrankPos : NumFieldMaxCond := by
  intro F _ _
  refine ⟨oneLeLogDiscr_2, fun x y => ?_⟩
  obtain ⟨hmul, haddAux, hneg, hnn, hdivAux, hnorm, -, hint⟩ := finrankBoundFinrankNonneg F x y
  refine ⟨hmul, haddAux, hneg, hnn, hdivAux, oneNeZeroHspanLe x, ?_, ?_, ?_, fun n => (hint n).1⟩
  · by_cases hx : x = 0
    · subst hx
      have : (0 : ℝ) ≤ finrank ℚ F * varLocalHeight (0 : 𝓞 F) := mul_nonneg (by positivity) hnn
      simpa [intHt] using this
    · rw [normEqNormFinrank x hx]
      exact (hnorm hx).2
  · intro hx
    rw [normEqNormFinrank x hx, infinitePlaceEqNormFinrank x hx]
  · intro L hL
    refine ⟨fun h w => ?_, lBound_8 hL⟩
    have h1 : w (x : F) ≤ Real.exp (varLocalHeight x) := by
      unfold varLocalHeight
      rw [Real.exp_log (by positivity)]
      exact (houseBound_14 w _).trans (le_max_right _ _)
    exact h1.trans (Real.exp_le_exp.2 h)
/-- 由 finrankFinrankPos_7 推出 NumFieldIdealCond_15。 -/ theorem arithmeticAux_57 : NumFieldIdealCond_15 := finrankFinrankPos_7
end Arithmetic.V.DegreeOneTransfer
end
end

end
