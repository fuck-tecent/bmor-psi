import Conjectures.Goldbach.AlreadSumProduct.GrowthFunctionSizes
import Conjectures.Goldbach.AlreadSumProduct.WittTaylorExpansion2
import Conjectures.Goldbach.AlreadSumProduct.CharacteristicPElimination7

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

/-! 用增长函数约束多项式的次数和系数。 -/

/- P.M00759 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP Polynomial Arithmetic.V Arithmetic.V.UniformlyEncardCond
open APF.ResGeo (PFC)
/-- 取值为 ⟨(.inl (.inl v.1.1), v.1.2), v.2⟩。 -/ private def inlAux_32 {σ ι ψ : Type} (n : ℕ) (v : inrE fun _ : σ => n) : inrE fun _ : (σ ⊕ ι) ⊕ ψ => n :=
  ⟨(.inl (.inl v.1.1), v.1.2), v.2⟩
/-- 取值为 ⟨(.inr (.inl (f, v.1.1)), v.1.2), v.2⟩。 -/ private def inrInl_15 {ι φ ζ : Type} (n : ℕ) (f : φ) (v : inrE fun _ : ζ => n) :
    inrE fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  ⟨(.inr (.inl (f, v.1.1)), v.1.2), v.2⟩
/-- 用多元多项式定义 mvPolyAux_55。 -/ private def mvPolyAux_55 {ι φ ζ : Type} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) (f : φ)
    (R : psIdl (PFC p) fun _ : ζ => n) : psIdl (PFC p) fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  MvPolynomial.X ⟨(.inr (.inr f), 0), hn⟩ ^ p ^ (n - 1) * MvPolynomial.rename (inrInl_15 n f) R
/-- 给出代入值的等价表达式。 -/ private theorem mvPolyEq_32 {ι κ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (PFC p) S]
    {n : ℕ} (z : Pt p κ S) (g : inrE (fun _ : ι => n) → inrE fun _ : κ => n)
    (Q : psIdl (PFC p) fun _ : ι => n) :
    ev (PFC p) _ z (MvPolynomial.rename g Q) =
      MvPolynomial.aeval (fun v => (z (g v).1.1).coeff (g v).1.2) Q :=
  MvPolynomial.aeval_rename _ _ _
/-- 化简左端为 mvPolyIteratedPreimage (β f) R (Z f)。 -/ private theorem arithmeticEq_2 {ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (PFC p) S]
    {n : ℕ} (hn : 0 < n) (x : Pt p ι S) (Z : φ → Pt p ζ S) (β : φ → WittVector p S) (f : φ)
    (R : psIdl (PFC p) fun _ : ζ => n) :
    ev (PFC p) _ (Arithmetic.LeadInlCarrier.elimAux_46 x Z β) (mvPolyAux_55 p hn f R) = mvPolyIteratedPreimage (β f) R (Z f) := by
  rw [mvPolyAux_55, map_mul, map_pow, mvPolyEq_32]
  exact congrArg₂ (· * ·) (congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)) rfl
/-- 证明两侧 ev 的值相同。 -/ private theorem arithmeticEqInl {σ ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (PFC p) S]
    {n : ℕ} (x : Pt p (σ ⊕ ι) S) (Z : φ → Pt p ζ S) (β : φ → WittVector p S)
    (Q : psIdl (PFC p) fun _ : σ => n) :
    ev (PFC p) _ (Arithmetic.LeadInlCarrier.elimAux_46 x Z β) (MvPolynomial.rename (inlAux_32 n) Q) =
      ev (PFC p) _ (fun l => x (.inl l)) Q :=
  mvPolyEq_32 _ _ _
/-- 选取满足所列约束的 q。 -/ private theorem wittVectorAlgebraMap_3 {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : UniformlyEncardCond γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ} (hn : 0 < n)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (etaleLam : 𝒜.CharZeroMvPolyCond_2 I)
    (hτ : MvPolyAevalCond_6 E τ) (hℬ : ElimInrH 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : psIdl K fun _ : ζ => n), (∀ i, (expBd ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ smDep p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (expBd ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈ submodAux_17 p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (PFC p)} (hc : AevalCond_2 I c) {m : ℕ}
    (A : Fin m → psIdl (PFC p) fun _ : σ => n) (R : Fin m → φ → psIdl (PFC p) fun _ : ζ => n)
    (hR : ∀ i f, R i f ∈ smDep p _ _ 1 k) (hh : MvPolynomial σ (PFC p))
    (H : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PFC p) S] (x : Pt p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → Pt p ζ S),
      let c' := fun g => WittVector.map (algebraMap (PFC p) S) (c g)
      (derivationAux_2 c' x 𝒜.D).coeff 0 ≠ 0 → evalDerivation c' x Θ 𝒜.W = 0 →
      (∀ f i, derivationAux_2 c' x 𝒜.D * Z f i = evalDerivation c' x Θ (𝒜.z f i)) →
      (∀ f, derivationAux_2 c' x 𝒜.D * β f = evalDerivation c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = mvPolyIteratedPreimage (β f) (R i f) (Z f)) ∧
        ev (PFC p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ hh) =
          ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) * q i)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (PFC p) Ω] (x : Pt p (σ ⊕ Option ν) Ω)
    (hinj : Function.Injective (ev (PFC p) (fun _ : σ ⊕ Option ν => n) x))
    (hD : (derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) Ω) (c g)) x ℬ.D).coeff 0 ≠ 0) :
    ∃ q : Fin m → Ω, (∀ i f (subringAux_16 : Pt p (Base 𝒜.W.natDegree M ζ) Ω) (β : WittVector p Ω),
      (∀ w, derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) Ω) (c g)) x ℬ.D * subringAux_16 w =
        evalDerivation (fun g => WittVector.map (algebraMap (PFC p) Ω) (c g)) x 0 (ℬ.z f w)) →
      derivationAux_2 (fun g => WittVector.map (algebraMap (PFC p) Ω) (c g)) x ℬ.D * β =
        evalDerivation (fun g => WittVector.map (algebraMap (PFC p) Ω) (c g)) x 0 (ℬ.β f) →
      ∃ P ∈ smDep p (fun _ : Base 𝒜.W.natDegree M ζ => n) (PFC p) 1 ((k' + 1 : ℕ) : ℝ),
        q i = mvPolyIteratedPreimage β P subringAux_16) ∧
      ev (PFC p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ hh) =
        ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) * q i := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (PFC p) Ω).injective p
  set c' : γ → WittVector p Ω := fun g => WittVector.map (algebraMap (PFC p) Ω) (c g) with hc'
  have hunit : IsUnit (derivationAux_2 c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, hValEqOne, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : Pt p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := derivationAux_2 c' x' with hχ
  set ϑ := x (.inr none) with hValuePos_4
  have hlev : cc.comp χ = derivationAux_2 (cc ∘ c') (cc ∘ x') := derivationEq_2 cc c' x'
  have hc0 : AevalCond_2 I (cc ∘ c') :=
    mvPolyAeval_2 (cc.comp (WittVector.map (algebraMap (ResGeo.PFC p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (hValEqOne.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, hlev, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    have hRatFuncEq_2 : derivationAux_2 (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← hlev]; exact hD0
    exact etaleLam Ω (cc ∘ c') (cc ∘ x') a hc0 hRatFuncEq_2 h.1 h.2
  obtain ⟨carrierAux_13, hMonic, hInjectiveEqCoeff⟩ := wittVectorConstantCoeff p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have hdegAux : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => carrierAux_13 (finCongr hdegAux.symm i) with hΘ
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    hMonic.trans (Fintype.prod_equiv (finCongr hdegAux) _ _ fun i => rfl)
  have hInjectiveEqFinCongr : Function.Injective fun i => cc (Θ i) := hInjectiveEqCoeff.comp (finCongr hdegAux.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by
    have := congrArg cc hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hEvalDerivationEqZero : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, hlev]
    have e1 : cc ∘ c' = algebraMap (ResGeo.PFC p) Ω ∘ fun g => (c g).coeff 0 :=
      funext fun g => WittVector.map_coeff _ _ _
    rw [e1]
    exact evalNeZero_11 p (ResGeo.PFC p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have hValueNonneg_21 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero hEvalDerivationEqZero hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, hcoefA, hexpAux⟩ := minpolyNe (WittVector p Ω) 𝒜.W.natDegree Θ ϑ u hu'
    fun h0 => hValueNonneg_21 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with univErase_21
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => hValueNonneg_21 (by rw [← hε i, map_mul, h0, zero_mul])
  have hInjectiveEqBy_3 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact hInjectiveEqFinCongr (sub_right_inj.1 this)
  have hwt : ∀ i, (expBd ε i).coeff 0 ≠ 0 := expBoundNeZero p ε hε0 hInjectiveEqBy_3
  have hDx : (derivationAux_2 c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  set Dv := hValEqOne.unit with hDv
  have hWittVectorEqUnitSpec : (Dv : WittVector p Ω) = χ 𝒜.D := hValEqOne.unit_spec
  have oneLeExpExp : ∀ i, evalDerivation c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [evalDerivation, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hAlgIndependentGt : ∀ j f w,
      χ 𝒜.D * (↑Dv⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) = evalDerivation c' x' (Θ j) (𝒜.z f w) :=
    fun j f w => by rw [← hWittVectorEqUnitSpec, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have hTrueEq : ∀ j f, χ 𝒜.D * (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) = evalDerivation c' x' (Θ j) (𝒜.β f) :=
    fun j f => by rw [← hWittVectorEqUnitSpec, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have H1 := fun j => H Ω x' (Θ j) (fun f => ↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j))
    (fun f w => ↑Dv⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) hDx (oneLeExpExp j)
  have H2 : ∀ j, _ := fun j => H1 j (fun f w => hAlgIndependentGt j f w) (fun f => hTrueEq j f)
  choose qjImpl hqjAux hSumMemRange_4 using H2
  have hSubringEq_10 : ∀ (subringAux_16 : Pt p (Base 𝒜.W.natDegree M ζ) Ω) f, (∀ w, derivationAux_2 c' x ℬ.D * subringAux_16 w =
      evalDerivation c' x 0 (ℬ.z f w)) →
      ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = subringAux_16 (.inl j) := by
    intro subringAux_16 f insertOnePoint j
    obtain ⟨-, -, hWittVector_19⟩ := hf f
    obtain ⟨hSubring_5, -, -, -⟩ := hWittVector_19 subringAux_16 insertOnePoint
    rw [hW] at hSubring_5
    exact (hcoefA j j.2).trans (hSubring_5 j).symm
  have hTU : ∀ (subringAux_16 : Pt p (Base 𝒜.W.natDegree M ζ) Ω) f, (∀ w, derivationAux_2 c' x ℬ.D * subringAux_16 w =
      evalDerivation c' x 0 (ℬ.z f w)) → cc (∑ i, expBd ε i ^ E) * cc (subringAux_16 (.inr (.inr ()))) = 1 := by
    intro subringAux_16 f insertOnePoint
    obtain ⟨-, -, hWittVector_19⟩ := hf f
    obtain ⟨-, -, -, hArithActionEq⟩ := hWittVector_19 subringAux_16 insertOnePoint
    rw [← map_mul, ← hτ (WittVector p Ω) ε, funext (hSubringEq_10 subringAux_16 f insertOnePoint), hArithActionEq, map_one]
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  obtain ⟨AddSubgroupCond, hIsUnitEq⟩ := hunit
  have hWittVectorEq_12 : ∀ w, derivationAux_2 c' x ℬ.D * ((↑AddSubgroupCond⁻¹ : WittVector p Ω) * evalDerivation c' x 0 (ℬ.z f₀ w)) =
      evalDerivation c' x 0 (ℬ.z f₀ w) := fun w => by rw [← hIsUnitEq, Units.mul_inv_cancel_left]
  have hsWImpl : cc (∑ i, expBd ε i ^ E) ≠ 0 := fun h0 => by
    have := hTU _ f₀ hWittVectorEq_12
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hExpBoundEq_2 : cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1) =
      ∑ j, (expBd ε j).coeff 0 ^ (E * p ^ (n - 1)) := by
    rw [map_sum, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, pow_mul]
    rfl
  refine ⟨fun i => (cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1))⁻¹ *
    ∑ j, (expBd ε j).coeff 0 ^ (E * p ^ (n - 1)) * qjImpl j i, ?_, ?_⟩
  · intro i f subringAux_16 β insertOnePoint hβ
    obtain ⟨hLatticeEqBy, hWittVector_20, hWittVector_19⟩ := hf f
    obtain ⟨hSubring_5, hSubring_3, hSubring_4, -⟩ := hWittVector_19 subringAux_16 insertOnePoint
    rw [hW] at hSubring_5 hSubring_3 hSubring_4
    set wittVector_121 := hLatticeEqBy.unit with hWittVectorEqEval
    have hWittVectorEqEval_2 : (wittVector_121 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := hLatticeEqBy.unit_spec
    set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω := fun j o => o.elim
      (↑wittVector_121⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) fun w => ↑Dv⁻¹ * ((𝒜.z f w).map χ).eval (Θ j) with evalAux_36
    have hβ' : β = ↑Dv⁻¹ * ↑wittVector_121 := by
      have := hWittVector_20 β hβ
      rw [← hWittVectorEqUnitSpec, ← hWittVectorEqEval_2] at this
      rw [← this, Units.inv_mul_cancel_left]
    have hEvalEq_9 : ∀ j, (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω).coeff 0 =
        (Z' j none).coeff 0 * β.coeff 0 := fun j => by
      have e : (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω) = Z' j none * β := by
        simp only [hβ', evalAux_36, Option.elim]
        calc (↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω)
            = ↑Dv⁻¹ * ((𝒜.β f).map χ).eval (Θ j) * (↑wittVector_121⁻¹ * ↑wittVector_121) := by rw [Units.inv_mul, mul_one]
          _ = _ := by ring
      rw [e, WittVector.mul_coeff_zero]
    set R' : psIdl (PFC p) (fun _ : Option ζ => n) :=
      MvPolynomial.rename (elimInr_17 n) (R i f) * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1)
      with hR'
    have hSubmodDepEqBy_2 : R' ∈ smDep p _ (PFC p) 1 ((k + 1 : ℕ) : ℝ) := by
      push_cast
      exact mulDep (mvPolyMembership_13 p _ (hR i f)) (mvPolyMembership_6 p _ hn none)
    have hy : ∀ j, qjImpl j i = β.coeff 0 ^ p ^ (n - 1) * ev (PFC p) (fun _ : Option ζ => n) (Z' j) R' :=
        fun j => by
      have e1 : ev (PFC p) (fun _ : Option ζ => n) (Z' j) R' =
          ev (PFC p) (fun _ : ζ => n) (fun w => (↑Dv⁻¹ : WittVector p Ω) *
          ((𝒜.z f w).map χ).eval (Θ j)) (R i f) * (Z' j none).coeff 0 ^ p ^ (n - 1) := by
        rw [hR', map_mul, map_pow]
        congr 1
        · exact MvPolynomial.aeval_rename _ _ _
        · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
      rw [hqjAux j i f, mvPolyIteratedPreimage, hEvalEq_9 j, e1, mul_pow]
      ring
    have hPowEqSubring : ∀ j w, ε j ^ M * Z' j w = ∑ l, subringAux_16 (.inr (.inl (w, l))) * ε j ^ (M - l) := by
      intro j w
      cases w with
      | none =>
        exact powEqSum_2 wittVector_121 (ε j) _ _ _
          (hexpAux M ((𝒜.β f).map χ) j (Polynomial.natDegree_map_le.trans (hM f).1)) hSubring_4
      | some w =>
        exact powEqSum_2 Dv (ε j) _ _ _
          (hexpAux M ((𝒜.z f w).map χ) j (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (hSubring_3 w)
    have key := tr p (PFC p) (Base 𝒜.W.natDegree M ζ) (Option ζ) Ω subringAux_16 ε Z'
      (fun w j => .inr (.inl (w, j)))
      R' hwt (fun j hj => ⟨.inl ⟨j, hj⟩, hSubringEq_10 subringAux_16 f insertOnePoint ⟨j, hj⟩⟩) hPowEqSubring hSubmodDepEqBy_2
    obtain ⟨P₁, hP₁, hFamEq⟩ := Submodule.mem_map.1 key
    refine ⟨MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩ ^ p ^ (n - 1) * P₁, ?_, ?_⟩
    · have := mulDep (mvPolyMembership_6 p (PFC p) hn (.inr (.inr ()) : Base 𝒜.W.natDegree M ζ)) hP₁
      convert this using 2
      push_cast
      ring
    · have hX : ev (PFC p) (fun _ : Base 𝒜.W.natDegree M ζ => n) subringAux_16
          (MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩) = (subringAux_16 (.inr (.inr ()))).coeff 0 :=
        MvPolynomial.aeval_X _ _
      have ht : (subringAux_16 (.inr (.inr ()))).coeff 0 ^ p ^ (n - 1) =
          (cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1))⁻¹ := by
        rw [← inv_pow, ← eq_inv_of_mul_eq_one_right (hTU subringAux_16 f insertOnePoint)]
        rfl
      rw [mvPolyIteratedPreimage, map_mul, map_pow, hX, ht]
      erw [hFamEq]
      simp only [hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  · have e : ∀ j, ev (PFC p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ hh) =
        ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) * qjImpl j i := hSumMemRange_4
    symm
    calc ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) *
          ((cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (expBd ε j).coeff 0 ^ (E * p ^ (n - 1)) * qjImpl j i)
        = (cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (expBd ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ∑ i, ev (PFC p) _ (fun l => x (.inl l)) (A i) * qjImpl j i := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = (cc (∑ i, expBd ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (expBd ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ev (PFC p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ hh) := by
          simp only [← e]
      _ = _ := by
          rw [← Finset.sum_mul, ← hExpBoundEq_2, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hsWImpl), one_mul]
/-- 证明条件 SubfieldMvPolyCond ℬ p n kt e c。 -/ private theorem impCastLe_2 {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' kt e : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : UniformlyEncardCond γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ} (hn : 0 < n) (hk : k ≤ kt)
    (hk' : k' + 1 ≤ kt)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (etaleLam : 𝒜.CharZeroMvPolyCond_2 I)
    (hτ : MvPolyAevalCond_6 E τ) (hℬ : ElimInrH 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : psIdl K fun _ : ζ => n), (∀ i, (expBd ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ smDep p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (expBd ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈ submodAux_17 p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (PFC p)} (hc : AevalCond_2 I c)
    (imp : SubfieldMvPolyCond 𝒜 p n k e c) : SubfieldMvPolyCond ℬ p n kt e c := by
  obtain ⟨m, A, R, hh, h0, he, supportCoeff_37, H⟩ := imp
  have hA : ∀ i, A i ∈ smDep p _ (PFC p) 1 ((kt : ℕ) : ℝ) := fun i =>
    depIffSupp.2 fun a ha => (depIffSupp.1 (supportCoeff_37 i).1 a ha).trans (Nat.cast_le.2 hk)
  rcases Arithmetic.LeadInlCarrier.wittVectorNeDerivation ℬ hℬ.trivial p n hn c with
    hzeroA | ⟨Ω, _, _, _, x₀, Z₀, β₀, hinj, hFacE, dependsOnAux_13, hβ₀, hG⟩
  · refine ⟨m, A, fun _ _ => 0, hh, h0, he, fun i => ⟨hA i, fun _ => Submodule.zero_mem _⟩, ?_⟩
    intro S _ _ _ x Θ β Z _ hD
    exact absurd (hzeroA S x) hD
  obtain ⟨q₀, hq₀, hInfinitePlaceEqLog⟩ :=
    wittVectorAlgebraMap_3 hn hM etaleLam hτ hℬ tr hc A R (fun i f => (supportCoeff_37 i).2 f) hh H Ω x₀ hinj hFacE
  choose P hP realAux_31 using fun i f => hq₀ i f (Z₀ f) (β₀ f) (dependsOnAux_13 f) (hβ₀ f)
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  refine ⟨m, A, P, hh, h0, he, fun i => ⟨hA i, fun f =>
    depIffSupp.2 fun a ha => (depIffSupp.1 (hP i f) a ha).trans (Nat.cast_le.2 hk')⟩, ?_⟩
  intro S _ _ _ x Θ β Z _ hD hΘ hZImpl hβ
  have key := fun G hG₀ => hG G hG₀ S x Θ Z β hD hΘ hZImpl hβ
  refine ⟨fun i => mvPolyIteratedPreimage (β f₀) (P i f₀) (Z f₀), fun i f => ?_, ?_⟩
  · have := key (mvPolyAux_55 p hn f₀ (P i f₀) - mvPolyAux_55 p hn f (P i f))
      (by rw [map_sub, arithmeticEq_2, arithmeticEq_2, ← realAux_31, ← realAux_31, sub_self])
    rwa [map_sub, arithmeticEq_2, arithmeticEq_2, sub_eq_zero] at this
  · have := key (MvPolynomial.rename (inlAux_32 n) (grpOver p _ _ hh) -
        ∑ i, MvPolynomial.rename (inlAux_32 n) (A i) * mvPolyAux_55 p hn f₀ (P i f₀))
      (by simp only [map_sub, map_sum, map_mul, arithmeticEqInl, arithmeticEq_2, ← realAux_31]; rw [hInfinitePlaceEqLog, sub_self])
    simpa only [map_sub, map_sum, map_mul, arithmeticEqInl, arithmeticEq_2, sub_eq_zero] using this
/-- 归纳得 (w ^ m).coeff 0 = w.coeff 0 ^ m。 -/ private theorem coeffEq_4 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (w : WittVector p S)
    (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]
/-- 证明 b + 2 ≤ G b。 -/ private theorem MonotoneCond.addBound_4 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have h2 := hG.2 b
  unfold arithmeticAux at h2
  omega
/-- 证明 2 * b + 4 ≤ G b。 -/ private theorem MonotoneCond.addBound_125 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : 2 * b + 4 ≤ G b := by
  have h0 : 2 * b + 4 ≤ (b + 2) ^ 2 := by nlinarith
  have h1 : (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have he : 2 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)
  have h2 : (a + b + 2) ^ 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
  have h3 : (a + b + 2) ^ (a + 10) ^ 2 ≤ G b := hG.2 b
  exact h0.trans (h1.trans (h2.trans h3))
/-- 证明单调性。 -/ private theorem MonotoneCond.monotoneGtPow {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) :
    Monotone fun i => G^[i] b := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [Function.iterate_succ_apply']
  exact (Nat.le_add_right _ 2).trans (hG.addBound_4 _)
/-- 证明 G (b + 1) + b + 1 ≤ G' b。 -/ private theorem MatIsSymmCases.logBd15 {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (b : ℕ) :
    G (b + 1) + b + 1 ≤ G' b := by
  have hG := h.1
  have e3A : G^[3] b = G (G (G b)) := rfl
  have h3 : G^[3] b ≤ G^[9] b := hG.monotoneGtPow b (by norm_num)
  have hb1 : G (b + 1) ≤ G (G b) := hG.1 ((Nat.le_add_right _ 1).trans (hG.addBound_4 b))
  have hy : G b + 2 ≤ G (G b) := hG.addBound_4 _
  have hb : b + 2 ≤ G b := hG.addBound_4 b
  have hd := hG.addBound_125 (G (G b))
  have := h.2 b
  omega
/-- 证明条件 ArithCond_29。 -/ theorem hstepLogBound : ArithCond_29 := by
  intro a G G' hstepA htrAux N M n k hna hn
  obtain ⟨E, k₀, naturalAux_42, hE, tr⟩ := htrAux N M n (k + 1) hna hn
  refine ⟨E, k + k₀ + 1, ?_, hE, by omega, ?_⟩
  · have := hstepA.logBd15 (N + M + k)
    have e : N + M + (k + 1) = N + M + k + 1 := by omega
    rw [e] at naturalAux_42
    omega
  intro γ σ ν ζ φ _ _ 𝒜 I τ ℬ hN hM etaleLam hτ hℬ p _ c e hc imp
  subst hN
  refine impCastLe_2 (k' := k₀) (kt := k + k₀ + 1) hn (by omega) (by omega) hM etaleLam hτ hℬ ?_
    hc imp
  intro p _ K _ _ η ζ' Ω _ _ x ε Z b R hw hcoefA hexpAux hR
  have key := tr p K η ζ' Ω x ε Z b R hw hcoefA hexpAux hR
  convert key using 2 with i
  rw [coeffEq_4, pow_mul]
end Arithmetic.V.SubIffFam
end
end

/- P.M34384 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP Polynomial Arithmetic.V.UniformlyEncardCond
section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}
/-- 证明各维特分量所需的子模条件。 -/ private theorem gcongrAux (hL : PrimeCharPCond_2) {c c' : ℝ} {a : WittVector p S} (h : OfEquivEquivCond p K n x c a)
    (hc : c ≤ c') : OfEquivEquivCond p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)
/-- 由单调性得各维特分量所需的子模条件。 -/ private theorem gcongrAux_2 (hL : PrimeCharPCond_2) {c c' : ℕ} {a : WittVector p S} (h : OfEquivEquivCond p K n x c a)
    (hc : c ≤ c') : OfEquivEquivCond p K n x c' a :=
  gcongrAux hL h (Nat.cast_le.2 hc)
omit [CharP K p] in
/-- 证明各维特分量所需的子模条件。 -/ private theorem wittVector_12 (c : ℝ) : OfEquivEquivCond p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _
/-- 证明各维特分量所需的子模条件。 -/ private theorem castOne (hL : PrimeCharPCond_2) (l : η) : OfEquivEquivCond p K n x ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l
/-- 由单调性得各维特分量所需的子模条件。 -/ private theorem wittVector_27 (hL : PrimeCharPCond_2) (c : ℕ) (m : ℤ) : OfEquivEquivCond p K n x c (m : WittVector p S) :=
  gcongrAux hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)
/-- 证明各维特分量所需的子模条件。 -/ private theorem arithmeticFixedDegree (hL : PrimeCharPCond_2) {c : ℕ} {a b : WittVector p S} (ha : OfEquivEquivCond p K n x c a)
    (hb : OfEquivEquivCond p K n x c b) : OfEquivEquivCond p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1
/-- 证明各维特分量所需的子模条件。 -/ private theorem arithmeticFixedDegree_4 (hL : PrimeCharPCond_2) {c : ℕ} {a : WittVector p S} (ha : OfEquivEquivCond p K n x c a) :
    OfEquivEquivCond p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2
/-- 证明各维特分量所需的子模条件。 -/ private theorem lenAux (hL : PrimeCharPCond_2) {c c' : ℕ} {a b : WittVector p S} (ha : OfEquivEquivCond p K n x c a)
    (hb : OfEquivEquivCond p K n x c' b) : OfEquivEquivCond p K n x (c + c' : ℕ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb
/-- 证明有限和满足 OfEquivEquivCond 条件。 -/ private theorem sumMembership_4 (hL : PrimeCharPCond_2) {c : ℕ} {ι : Type} (s : Finset ι) (f : ι → WittVector p S)
    (h : ∀ i ∈ s, OfEquivEquivCond p K n x c (f i)) : OfEquivEquivCond p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (OfEquivEquivCond p K n x c) (fun _ _ => arithmeticFixedDegree hL) (wittVector_12 _) h
/-- 归纳得各维特分量所需的子模条件。 -/ private theorem wittVectorSucc (hL : PrimeCharPCond_2) {c : ℕ} {a : WittVector p S} (ha : OfEquivEquivCond p K n x c a) (m : ℕ) :
    OfEquivEquivCond p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using wittVector_27 hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact lenAux hL ih ha
/-- 证明各维特分量所需的子模条件。 -/ private theorem evalAux_3 (hL : PrimeCharPCond_2) {c D : ℕ} (q : (WittVector p S)[X]) (θ : WittVector p S)
    (hq : ∀ m, OfEquivEquivCond p K n x c (q.coeff m)) (hθ : OfEquivEquivCond p K n x c θ) (hD : q.natDegree ≤ D) :
    OfEquivEquivCond p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine sumMembership_4 hL _ _ fun m hm => gcongrAux_2 hL (lenAux hL (hq m) (wittVectorSucc hL hθ m)) ?_
  have hm' : m + 1 ≤ D + 1 := Finset.mem_range.1 hm
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ hm'
omit [CharP K p] in
/-- 证明各维特分量所需的子模条件。 -/ private theorem wittVectorTeichmuller_2 {c : ℝ} {a : WittVector p S} (h : OfEquivEquivCond p K n x c a) :
    OfEquivEquivCond p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]; exact Submodule.zero_mem _
end Laws
section Roots
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}
/-- 由定义得 WittVector.constantCoeff a = a.coeff 0。 -/ private theorem wittVectorEqCoeff_9 {R : Type} [CommRing R] (a : WittVector p R) :
    WittVector.constantCoeff a = a.coeff 0 := rfl
/-- 证明 (a ^ m).coeff 0 = a.coeff 0 ^ m。 -/ private theorem coeffEq_31 {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← wittVectorEqCoeff_9, map_pow, wittVectorEqCoeff_9]
/-- 用维特向量映射定义 proj。 -/ private abbrev proj (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)
/-- 取值为 WittVector.map (Pi.constRingHom (Fin N) Ω)。 -/ private abbrev wittVec3 : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)
/-- 证明 a.coeff j i = (proj i a).coeff j。 -/ private theorem coeffEqProj (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (proj i a).coeff j := by
  simp [WittVector.map_coeff]
/-- 证明 a = b。 -/ private theorem wEq_3 {a b : WittVector p (Fin N → Ω)} (h : ∀ i, proj i a = proj i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [coeffEqProj, coeffEqProj, h]
/-- 证明 proj i (wittVec3 a) = a。 -/ private theorem projEqA (i : Fin N) (a : WittVector p Ω) : proj i (wittVec3 a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]
/-- 化简左端为 f i。 -/ private theorem projEq_9 (i : Fin N) (f : Fin N → WittVector p Ω) :
    proj i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]
/-- 给出 proj i ((q.map wittVec3).eval t) 的等价表达式。 -/ private theorem projEqEval (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    proj i ((q.map wittVec3).eval t) = q.eval (proj i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (proj (p := p) (Ω := Ω) i).comp (wittVec3 (p := p) (Ω := Ω) (N := N)) = RingHom.id _ := RingHom.ext (projEqA i)
  rw [this, Polynomial.map_id]
/-- 证明 (q.eval a).coeff 0 = (q.eval b).coeff 0。 -/ private theorem evalEq_76 (q : (WittVector p Ω)[X]) {a b : WittVector p Ω} (h : a.coeff 0 = b.coeff 0) :
    (q.eval a).coeff 0 = (q.eval b).coeff 0 := by
  have ha : (q.eval a).coeff 0 = (q.map WittVector.constantCoeff).eval (a.coeff 0) := by
    rw [eval_map, ← wittVectorEqCoeff_9 a, eval₂_at_apply]; rfl
  have hb : (q.eval b).coeff 0 = (q.map WittVector.constantCoeff).eval (b.coeff 0) := by
    rw [eval_map, ← wittVectorEqCoeff_9 b, eval₂_at_apply]; rfl
  rw [ha, hb, h]
/-- 证明含维特坐标的等式。 -/ private theorem wittVectorEqCoeff_8 {M : ℕ} (c : Fin (M + 1) → WittVector p Ω) (I : WittVector p (Fin N → Ω))
    (i : Fin N) : (∑ j : Fin (M + 1), wittVec3 (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← wittVectorEqCoeff_9, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, wittVectorEqCoeff_9, wittVectorEqCoeff_9, WittVector.map_coeff]
  rfl
end Roots
/-- 化简左端为 z。 -/ private theorem sumEqZ {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F) (ht : t ≠ 0)
    (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) : ∑ j : Fin (M + 1), c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring
section Bounds
/-- 证明 (x + 2) ^ 3 ≤ G x。 -/ private theorem powBoundAux_440 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (x : ℕ) : (x + 2) ^ 3 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  have h3 : 3 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2)
  calc (x + 2) ^ 3 ≤ (a + x + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
/-- 证明 x + 2 ≤ G x。 -/ private theorem addBound_231 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (x : ℕ) : x + 2 ≤ G x :=
  le_trans (Nat.le_self_pow (by norm_num) _) (powBoundAux_440 hG x)
/-- 归纳得 x ≤ G^[i] x。 -/ private theorem xLePow_11 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (i x : ℕ) : x ≤ G^[i] x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_trans (Nat.le_add_right _ 2) (addBound_231 hG _))
/-- 以 G' (N + M + k) 作为左端的上界。 -/ private theorem addBound_158 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatIsSymmCases a G G') {N M k c₂ c₄ : ℕ}
    (h₂ : c₂ ≤ G (N + 2)) (h₄ : c₄ ≤ G (1 + (1 + M * c₂ + M * (N + 2)))) :
    c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G' (N + M + k) := by
  obtain ⟨hG, hG'⟩ := hS
  have hc := powBoundAux_440 hG
  have hx := addBound_231 hG
  set b := N + M + k with hb
  set y₁ := G b
  set y₂ := G y₁
  set y₃ := G y₂
  set y₄ := G y₃
  have e₁ := hx b
  have e₂ := hx y₁
  have e₃ := hx y₂
  have e₄ := hx y₃
  have hc₂ : c₂ ≤ y₂ := h₂.trans (hG.1 (by omega))
  have ht : 1 + (1 + M * c₂ + M * (N + 2)) ≤ y₃ := by
    have hM : M ≤ y₂ := by omega
    have hN : N + 2 ≤ y₂ := by omega
    have m₁ : M * c₂ ≤ y₂ * y₂ := Nat.mul_le_mul hM hc₂
    have m₂ : M * (N + 2) ≤ y₂ * y₂ := Nat.mul_le_mul hM hN
    have toIntegerAux := hc y₂
    nlinarith
  have hc₄ : c₄ ≤ y₄ := h₄.trans (hG.1 ht)
  have hfin : c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G y₄ := by
    have hk : k ≤ y₄ := by omega
    have hN : N + 4 ≤ y₄ + 4 := by omega
    have m₁ : c₄ * k ≤ y₄ * y₄ := Nat.mul_le_mul hc₄ hk
    have m₂ : (N + 4) * (c₄ * k + 1) ≤ (y₄ + 4) * (y₄ * y₄ + 1) := Nat.mul_le_mul hN (by omega)
    have toIntegerAux := hc y₄
    nlinarith
  have h5 : G y₄ = G^[5] b := rfl
  have h9Aux : G^[5] b ≤ G^[9] b := by
    rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
    exact hG.1.iterate 5 (xLePow_11 hG 4 b)
  rw [h5] at hfin
  exact hfin.trans (h9Aux.trans (hG' b))
end Bounds
/-- 证明条件 ArithCond_31。 -/ theorem addBoundSuccPos : ArithCond_31 := by
  intro a G G' hS hR N M n k hna hn
  obtain ⟨c₂, hWittVector_22, hc₂⟩ := hR N 2 n hna
  obtain ⟨c₄, hWittVector_24, hc₄⟩ := hR 1 (1 + M * c₂ + M * (N + 2)) n hna
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), addBound_158 hS hWittVector_22 hWittVector_24, Nat.succ_pos _, ?_⟩
  intro p hp K hK hKpAux η ζ Ω mvPowerSeriesPderiv hKInclusion_2 x ε Z b R hw hx hZImpl aevalCoeff_5
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have hCoeffLeN : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, hvAux⟩ : ∃ v : Fin N → Ω, v = fun i => (expBd ε i).coeff 0 := ⟨_, rfl⟩
  have hMulEq_28 : ∀ i, v i = d i * e i := fun i => by
    simp only [hvAux, hd, he, expBd, ← hg, WittVector.mul_coeff_zero]
  have hv0Aux : ∀ i, v i ≠ 0 := fun i => by rw [hvAux]; exact hw i
  have hd0Aux : ∀ i, d i ≠ 0 := fun i => by
    have h := hv0Aux i; rw [hMulEq_28 i] at h; exact left_ne_zero_of_mul h
  have he0 : ∀ i, e i ≠ 0 := fun i => by
    have h := hv0Aux i; rw [hMulEq_28 i] at h; exact right_ne_zero_of_mul h
  obtain ⟨u₀, minimalPeriodA⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, minimalPeriodA]; exact mul_inv_cancel₀ (hv0Aux i)
  have hcoefA : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) (wittVec3 (x l))) →
        ∀ m, OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) ((g.map wittVec3).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · have h1 : g.coeff N = 1 := by have h := hgm.coeff_natDegree; rwa [hCoeffLeN] at h
      rw [hm, h1, map_one]
      simpa using wittVector_27 (K := K)   (n := n) (x := F) monotoneWittVector 1 1
    · rw [coeff_eq_zero_of_natDegree_lt (hCoeffLeN ▸ hm), map_zero]; exact wittVector_12 _
  have hWittVector_3 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) (wittVec3 (x l))) →
        ∀ m, OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) (((derivative g).map wittVec3).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : OfEquivEquivCond p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) := by
      simpa using wittVector_27 (K := K) (n := n) (x := F) monotoneWittVector 0 (m + 1)
    simpa using lenAux monotoneWittVector (hcoefA F hF (m + 1)) h1
  have hWittVectorEqNatDegreeMapLe : (g.map (wittVec3 (N := N))).natDegree ≤ N := natDegree_map_le.trans hCoeffLeN.le
  have hDLeN : ((derivative g).map (wittVec3 (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [hCoeffLeN]; exact Nat.sub_le N 1))
  have hWittVector : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) →
        (∀ l, OfEquivEquivCond p K n F ((1 : ℕ) : ℝ) (wittVec3 (x l))) →
          OfEquivEquivCond p K n F ((N + 1) * 1 : ℕ) (((derivative g).map wittVec3).eval (WittVector.teichmuller p e)) :=
    fun F heAux hF => evalAux_3 monotoneWittVector _ _ (hWittVector_3 F hF) heAux hDLeN
  have hNatDegreeLeN : (((derivative g).map wittVec3).eval (WittVector.teichmuller p e)).coeff 0 = d := funext fun i => by
    rw [coeffEqProj, projEqEval]
    simp only [proj, WittVector.map_teichmuller, hd]
    exact evalEq_76 _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map wittVec3).eval (WittVector.teichmuller p e) *
      WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, hNatDegreeLeN, WittVector.teichmuller_coeff_zero]
    funext i; exact (hMulEq_28 i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => wittVec3 (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have hWittVectorEqGen : OfEquivEquivCond p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := castOne monotoneWittVector none
  have hGenEq_2 : ∀ l, OfEquivEquivCond p K n F₁ ((1 : ℕ) : ℝ) (wittVec3 (x l)) := fun l => castOne monotoneWittVector (some l)
  have hWittVectorEqGen_2 : OfEquivEquivCond p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) := castOne monotoneWittVector none
  have hWittVectorEqGen_3 : OfEquivEquivCond p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := castOne monotoneWittVector (some none)
  have hWittVectorEqCastOne : ∀ l, OfEquivEquivCond p K n F₂ ((1 : ℕ) : ℝ) (wittVec3 (x l)) := fun l => castOne monotoneWittVector (some (some l))
  have hv₁ : OfEquivEquivCond p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := wittVectorTeichmuller_2 (lenAux monotoneWittVector (hWittVector F₁ hWittVectorEqGen hGenEq_2) hWittVectorEqGen)
    rw [hΛ] at h
    exact gcongrAux_2 monotoneWittVector h (by omega)
  set submonoidAux_6 := ((derivative g).map wittVec3).eval (WittVector.teichmuller p e) * WittVector.teichmuller p u₀ with poly118
  have hI : OfEquivEquivCond p K n F₂ ((N + 2 : ℕ) : ℝ) submonoidAux_6 :=
    gcongrAux_2 monotoneWittVector (lenAux monotoneWittVector (hWittVector F₂ hWittVectorEqGen_3 hWittVectorEqCastOne) hWittVectorEqGen_2) (by omega)
  have hI0 : submonoidAux_6.coeff 0 = fun i => (e i)⁻¹ := by
    rw [poly118, WittVector.mul_coeff_zero, hNatDegreeLeN, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, minimalPeriodA]
    rw [hMulEq_28 i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hd0Aux i), one_mul]
  set wittVectorCoeff_6 : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with hMatrixEq_4
  have hε0 : wittVectorCoeff_6.coeff 0 = e := by rw [hMatrixEq_4, WittVector.coeff_mk, he]
  have hDerivativeEq_5 : (((derivative g).map wittVec3).eval wittVectorCoeff_6).coeff 0 = d := funext fun i => by
    rw [coeffEqProj, projEqEval, hMatrixEq_4, projEq_9, hd]
  have hInfinitePlace : OfEquivEquivCond p K n F₂ c₂ wittVectorCoeff_6 := by
    refine hc₂ p K _ _ F₂ (g.map wittVec3) wittVectorCoeff_6 (e * u₀) hWittVectorEqNatDegreeMapLe
      (fun m => gcongrAux_2 monotoneWittVector (hcoefA F₂ hWittVectorEqCastOne m) (by norm_num)) ?_ ?_ ?_ ?_
    · refine wEq_3 fun i => ?_
      rw [projEqEval, hMatrixEq_4, projEq_9, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, hDerivativeEq_5]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, minimalPeriodA]
      rw [hMulEq_28 i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (hd0Aux i)]
    · rw [hε0]; exact gcongrAux_2 monotoneWittVector hWittVectorEqGen_3 (by norm_num)
    · rw [map_mul]; exact gcongrAux_2 monotoneWittVector (lenAux monotoneWittVector hWittVectorEqGen_3 hWittVectorEqGen_2) (by norm_num)
  set subringZMod : ζ → WittVector p (Fin N → Ω) := fun w => WittVector.mk p fun j i => (Z i w).coeff j with hZModEqSubgroup
  have hZ0 : ∀ w, (∑ j : Fin (M + 1), wittVec3 (x (b w j)) * submonoidAux_6 ^ (j : ℕ)).coeff 0 = (subringZMod w).coeff 0 := fun w => by
    funext i
    rw [wittVectorEqCoeff_8, hI0]
    simp only [hZModEqSubgroup, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (hZImpl i w)
    simp only [map_mul, map_pow, map_sum, wittVectorEqCoeff_9] at hz
    exact sumEqZ _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, OfEquivEquivCond p K n F₂ c₄ (subringZMod w) := fun w => by
    have hA : OfEquivEquivCond p K n F₂ (M * c₂ : ℕ) (wittVectorCoeff_6 ^ M) := wittVectorSucc monotoneWittVector hInfinitePlace M
    have hB : OfEquivEquivCond p K n F₂ (1 + M * c₂ : ℕ) (-(∑ j : Fin (M + 1), wittVec3 (x (b w j)) * wittVectorCoeff_6 ^ (M - j))) :=
      arithmeticFixedDegree_4 monotoneWittVector (sumMembership_4 monotoneWittVector _ _ fun j _ => gcongrAux_2 monotoneWittVector
        (lenAux monotoneWittVector (hWittVectorEqCastOne _) (wittVectorSucc monotoneWittVector hInfinitePlace (M - j)))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : OfEquivEquivCond p K n F₂ (1 + M * (N + 2) : ℕ)
        (∑ j : Fin (M + 1), wittVec3 (x (b w j)) * submonoidAux_6 ^ (j : ℕ)) :=
      sumMembership_4 monotoneWittVector _ _ fun j _ => gcongrAux_2 monotoneWittVector
        (lenAux monotoneWittVector (hWittVectorEqCastOne _) (wittVectorSucc monotoneWittVector hI j))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _)
    refine hc₄ p K _ _ F₂ (C (wittVectorCoeff_6 ^ M) * X + C (-(∑ j : Fin (M + 1), wittVec3 (x (b w j)) * wittVectorCoeff_6 ^ (M - j))))
      (subringZMod w) ((submonoidAux_6 ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine arithmeticFixedDegree monotoneWittVector ?_ ?_
      · split_ifs
        · exact gcongrAux_2 monotoneWittVector hA ((Nat.le_add_left _ 1).trans (Nat.le_add_right _ _))
        · exact wittVector_12 _
      · split_ifs
        · exact gcongrAux_2 monotoneWittVector hB (Nat.le_add_right _ _)
        · exact wittVector_12 _
    · refine wEq_3 fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, hMatrixEq_4, hZModEqSubgroup, projEq_9, projEqA]
      rw [hZImpl i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [coeffEq_31, coeffEq_31, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← hZ0 w]
      exact gcongrAux_2 monotoneWittVector (wittVectorTeichmuller_2 hΨ)
        (Nat.add_le_add_right (Nat.le_add_right 1 _) _)
    · exact gcongrAux_2 monotoneWittVector (wittVectorTeichmuller_2 (wittVectorSucc monotoneWittVector hI M)) (Nat.le_add_left _ _)
  have hSubringZModEq_2 : ev K (fun _ : ζ => n) subringZMod R = fun i => ev K _ (Z i) R := funext fun i => by
    change Pi.evalAlgHom K (fun _ => Ω) i (ev K _ subringZMod R) = ev K _ (Z i) R
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem : (fun i => ev K _ (Z i) R : Fin N → Ω) ∈ submodAux_17 p K n F₂ ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := (monotoneWittVector p K n _ _ F₂).2.2.2.2.2.2.2 ζ subringZMod c₄ k hZc (Submodule.mem_map_of_mem aevalCoeff_5)
    rw [AlgHom.toLinearMap_apply, hSubringZModEq_2] at h
    exact (monotoneWittVector p K n _ _ F₂).1 (by push_cast; linarith) h
  have hclAux := submodMemMap p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2) (c₄ * k + 1) hn hvu hv₁ _ hmem
  have hCoeffEq_4 : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, wittVectorEqCoeff_9]
  have hfin := submodMemMap_2 p K n N η Ω x e _ hn hCoeffEq_4 _ hclAux
  have key : ∑ i, (expBd ε i ^ (c₄ * k + 1)).coeff 0 ^ p ^ (n - 1) * ev K _ (Z i) R =
      ∑ i, (v ^ ((c₄ * k + 1) * p ^ (n - 1)) * fun i => ev K _ (Z i) R : Fin N → Ω) i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply, pow_mul, coeffEq_31, hvAux]
  rw [key]
  exact hfin
end Arithmetic.V.SubIffFam
end
end

/- P.M78514 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.submoduleMatrix.RationalPointAux
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Arithmetic.V.DegreeOneTransfer Arithmetic.V.DegreeOneTransfer.SubstitutionMonTheory Arithmetic.V.DegreeOneTransfer.IntegersIsHomogMonomTheory
open Arithmetic.V.DegreeOneTransfer.HboundsAbsNormTopTheory Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.EffectiveForm.MatFld.RelationsTotalDegreeMonomTheory
open Fintype (card)
/-- 证明 x + z ≤ y ^ (max i j + 1)。 -/ private theorem addLeMax_18 {y i j x z : ℕ} (hy : 2 ≤ y) (hx : x ≤ y ^ i) (hz : z ≤ y ^ j) :
    x + z ≤ y ^ (max i j + 1) := by
  have h1 : y ^ i ≤ y ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left i j)
  have h2 : y ^ j ≤ y ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right i j)
  calc x + z ≤ y ^ max i j * 2 := by omega
    _ ≤ y ^ max i j * y := Nat.mul_le_mul_left _ hy
    _ = y ^ (max i j + 1) := (pow_succ y _).symm
/-- 证明 x ≤ y ^ K。 -/ private theorem xLePow_28 {y x K : ℕ} (hy : 2 ≤ y) (N : ℕ) (hK : N + 3 ≤ K)
    (hx : x ≤ 8 * y ^ N) : x ≤ y ^ K := by
  have h : 2 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left hy 3
  calc x ≤ y ^ N * 2 ^ 3 := by omega
    _ ≤ y ^ N * y ^ 3 := Nat.mul_le_mul_left _ h
    _ = y ^ (N + 3) := (pow_add y N 3).symm
    _ ≤ y ^ K := Nat.pow_le_pow_right (by omega) hK
/-- 证明 x * z ≤ y ^ (i + j)。 -/ private theorem mulLePow_30 {y i j x z : ℕ} (hx : x ≤ y ^ i) (hz : z ≤ y ^ j) :
    x * z ≤ y ^ (i + j) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hz
/-- 证明 x ^ c ≤ y ^ (i * c)。 -/ private theorem powBoundAux_154 {y i x : ℕ} (hx : x ≤ y ^ i) (c : ℕ) : x ^ c ≤ y ^ (i * c) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx c
/-- 证明 x ≤ y ^ x。 -/ private theorem addLePow_48 {y : ℕ} (hy : 2 ≤ y) (x : ℕ) : x ≤ y ^ x :=
  (Nat.lt_pow_self (by omega)).le
/-- 证明 x ≤ y ^ j。 -/ private theorem xLePow_15 {y i j x : ℕ} (hy : 1 ≤ y) (hx : x ≤ y ^ i) (h : i ≤ j) :
    x ≤ y ^ j :=
  hx.trans (Nat.pow_le_pow_right hy h)
/-- 证明 m.factorial ≤ y ^ (m * m)。 -/ private theorem factorialLePow_18 {y : ℕ} (hy : 2 ≤ y) (m : ℕ) : m.factorial ≤ y ^ (m * m) :=
  (Nat.factorial_le_pow m).trans ((Nat.pow_le_pow_left (addLePow_48 hy m) m).trans_eq
    (pow_mul y m m).symm)
/-- 证明 x ≤ G Z。 -/ private theorem powBoundAux_50 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) {Z x c : ℕ}
    (hx : x ≤ (Z + 2) ^ c) (hc : c ≤ (a + 10) ^ 2) : x ≤ G Z :=
  hx.trans ((Nat.pow_le_pow_left (by omega) c).trans
    ((Nat.pow_le_pow_right (by omega) hc).trans (hG.2 Z)))
/-- 证明 x < G x。 -/ private theorem nLeAdd {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (x : ℕ) : x < G x :=
  powBoundAux_50 hG (x := x + 1) (c := 1) (by rw [pow_one]; omega) (Nat.one_le_pow _ _ (by omega))
/-- 以 (z + 2) ^ (32 + 10 * a) 作为左端的上界。 -/ private theorem logBound_6 {a z d k b a' κ E m addSubgroupLam c₀ N₂ Gg TopSubringTopEquivLeftInvEqRightData hNonsingInvMulEq W₀ PullBindCond T A S₀ M : ℕ}
    (hz : 100 ≤ z) (hd : d ≤ z) (hk : k ≤ z) (hb : b ≤ z) (ha' : a' ≤ z) (hκ : κ ≤ z) (hE : E ≤ z)
    (hm : m ≤ z) (short3 : addSubgroupLam ≤ z) (hc₀ : c₀ ≤ z) (hN₂ : N₂ ≤ z) (hFAux : Gg ≤ z) (polynomialEval_19 : TopSubringTopEquivLeftInvEqRightData ≤ z)
    (hGX : hNonsingInvMulEq ≤ z) (monic36 : W₀ = κ * k + addSubgroupLam + 2) (hSumMemRange : PullBindCond = Gg * (k + 1) + 2 * d)
    (hT : T = k + b * k + (d + 1 + E) * PullBindCond + 2 * W₀) (hA : A = c₀ * T + 1 + a' * W₀ + d * a' * W₀)
    (hCard4 : S₀ = 4 * d * A * (4 * W₀ * d + 1) ^ a)
    (hM : M = (S₀ + d + 2) * TopSubringTopEquivLeftInvEqRightData + (k + 2 + T) + (S₀ + d + 2) + N₂ +
      (k + d * (2 * PullBindCond + W₀ + m * W₀ + 1) + m * m)) :
    4 + 1 + (addSubgroupLam + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1 + (M + 3) * hNonsingInvMulEq) + 3 ≤
      (z + 2) ^ (32 + 10 * a) := by
  have hy : 2 ≤ z + 2 := by omega
  have hy1 : 1 ≤ z + 2 := by omega
  have aevalEq_50 : ∀ x, x ≤ z + 2 → x ≤ (z + 2) ^ 1 := fun x h => by rw [pow_one]; exact h
  have up : ∀ {x i : ℕ}, x ≤ (z + 2) ^ i → ∀ j, i ≤ j → x ≤ (z + 2) ^ j :=
    fun h j hij => xLePow_15 hy1 h hij
  have hDistStrictBound := aevalEq_50 d (by omega)
  have hLogLeZ_2 := aevalEq_50 k (by omega)
  have hAevalEqEq_9 := aevalEq_50 (k + 1) (by omega)
  have hbz := aevalEq_50 b (by omega)
  have hDerivationEq_3 := aevalEq_50 a' (by omega)
  have hAevalEqEq_13 := aevalEq_50 κ (by omega)
  have hEq43 := aevalEq_50 E (by omega)
  have mulRightAux := aevalEq_50 m (by omega)
  have hCz := aevalEq_50 addSubgroupLam (by omega)
  have hAevalEqEq_12 := aevalEq_50 c₀ (by omega)
  have reflAux_9 := aevalEq_50 N₂ (by omega)
  have hAevalEqEq_16 := aevalEq_50 Gg (by omega)
  have hAevalEqEq_14 := aevalEq_50 TopSubringTopEquivLeftInvEqRightData (by omega)
  have hAevalEqEq_10 := aevalEq_50 hNonsingInvMulEq (by omega)
  have hMulMemLattice_2 := aevalEq_50 2 (by omega)
  have hPowBound_124 := aevalEq_50 4 (by omega)
  have hAevalEqEq_11 := aevalEq_50 8 (by omega)
  have hSubDistinct := aevalEq_50 1 (by omega)
  have hW : W₀ ≤ (z + 2) ^ 5 := by
    have h1 := up (mulLePow_30 hAevalEqEq_13 hLogLeZ_2) 2 (by norm_num)
    have h2 := up hCz 2 (by norm_num)
    have h3 := up hMulMemLattice_2 2 (by norm_num)
    exact xLePow_28 hy 2 (by omega) (by rw [monic36]; linarith)
  have hP : PullBindCond ≤ (z + 2) ^ 5 := by
    have h1 := up (mulLePow_30 hAevalEqEq_16 hAevalEqEq_9) 2 (by norm_num)
    have h2 := up (mulLePow_30 hMulMemLattice_2 hDistStrictBound) 2 (by norm_num)
    exact xLePow_28 hy 2 (by omega) (by rw [hSumMemRange]; linarith)
  have hD1 : d + 1 + E ≤ (z + 2) ^ 4 := xLePow_28 hy 1 (by omega) (by linarith)
  have hTT : T ≤ (z + 2) ^ 12 := by
    have h1 := up hLogLeZ_2 9 (by norm_num)
    have h2 := up (mulLePow_30 hbz hLogLeZ_2) 9 (by norm_num)
    have h3 := up (mulLePow_30 hD1 hP) 9 (by norm_num)
    have h4 := up (mulLePow_30 hMulMemLattice_2 hW) 9 (by norm_num)
    exact xLePow_28 hy 9 (by omega) (by rw [hT]; linarith)
  have hIntegrableGtMul_2 : A ≤ (z + 2) ^ 16 := by
    have h1 := up (mulLePow_30 hAevalEqEq_12 hTT) 13 (by norm_num)
    have h2 := up hSubDistinct 13 (by norm_num)
    have h3 := up (mulLePow_30 hDerivationEq_3 hW) 13 (by norm_num)
    have h4 := up (mulLePow_30 (mulLePow_30 hDistStrictBound hDerivationEq_3) hW) 13 (by norm_num)
    exact xLePow_28 hy 13 (by omega) (by rw [hA]; linarith)
  have hV : 4 * W₀ * d + 1 ≤ (z + 2) ^ 10 := by
    have h1 := up (mulLePow_30 (mulLePow_30 hPowBound_124 hW) hDistStrictBound) 7 (by norm_num)
    have h2 := up hSubDistinct 7 (by norm_num)
    exact xLePow_28 hy 7 (by omega) (by linarith)
  have hPowEqBy_181 : S₀ ≤ (z + 2) ^ (18 + 10 * a) := by
    rw [hCard4]
    exact up (mulLePow_30 (mulLePow_30 (mulLePow_30 hPowBound_124 hDistStrictBound) hIntegrableGtMul_2) (powBoundAux_154 hV a))
      _ (by omega)
  have hPowEqBy_296 : S₀ + d + 2 ≤ (z + 2) ^ (21 + 10 * a) := by
    have h2 := up hDistStrictBound (18 + 10 * a) (by omega)
    have h3 := up hMulMemLattice_2 (18 + 10 * a) (by omega)
    exact xLePow_28 hy (18 + 10 * a) (by omega) (by linarith)
  have hPowEqBy_303 : k + 2 + T ≤ (z + 2) ^ 15 := by
    have h1 := up hLogLeZ_2 12 (by norm_num)
    have h2 := up hMulMemLattice_2 12 (by norm_num)
    exact xLePow_28 hy 12 (by omega) (by linarith)
  have hPowEqBy_249 : k + d * (2 * PullBindCond + W₀ + m * W₀ + 1) + m * m ≤ (z + 2) ^ 16 := by
    have hinAux : 2 * PullBindCond + W₀ + m * W₀ + 1 ≤ (z + 2) ^ 9 := by
      have h1 := up (mulLePow_30 hMulMemLattice_2 hP) 6 (by norm_num)
      have h2 := up hW 6 (by norm_num)
      have h3 := up (mulLePow_30 mulRightAux hW) 6 (by norm_num)
      have h4 := up hSubDistinct 6 (by norm_num)
      exact xLePow_28 hy 6 (by omega) (by linarith)
    have h1 := up (mulLePow_30 hDistStrictBound hinAux) 13 (by norm_num)
    have h2 := up hLogLeZ_2 13 (by norm_num)
    have h3 := up (mulLePow_30 mulRightAux mulRightAux) 13 (by norm_num)
    exact xLePow_28 hy 13 (by omega) (by linarith)
  have card128 : M ≤ (z + 2) ^ (25 + 10 * a) := by
    have h1 := up (mulLePow_30 hPowEqBy_296 hAevalEqEq_14) (22 + 10 * a) (by omega)
    have h2 := up hPowEqBy_303 (22 + 10 * a) (by omega)
    have h3 := up hPowEqBy_296 (22 + 10 * a) (by omega)
    have h4 := up reflAux_9 (22 + 10 * a) (by omega)
    have h5 := up hPowEqBy_249 (22 + 10 * a) (by omega)
    exact xLePow_28 hy (22 + 10 * a) (by omega) (by rw [hM]; linarith)
  have hM3 : M + 3 ≤ (z + 2) ^ (28 + 10 * a) := by
    have h1 := up (aevalEq_50 3 (by omega)) (25 + 10 * a) (by omega)
    exact xLePow_28 hy (25 + 10 * a) (by omega) (by linarith)
  have h1 := up (mulLePow_30 hM3 hAevalEqEq_10) (29 + 10 * a) (by omega)
  have h2 := up hPowBound_124 (29 + 10 * a) (by omega)
  have h3 := up hSubDistinct (29 + 10 * a) (by omega)
  have h4 := up (aevalEq_50 (addSubgroupLam + 1) (by omega)) (29 + 10 * a) (by omega)
  have h5 := up (mulLePow_30 (mulLePow_30 hAevalEqEq_11 hEq43) (powBoundAux_154 hDistStrictBound 2))
    (29 + 10 * a) (by omega)
  have h6Aux := up (aevalEq_50 (N₂ + 1) (by omega)) (29 + 10 * a) (by omega)
  have h7 := up (aevalEq_50 3 (by omega)) (29 + 10 * a) (by omega)
  exact xLePow_28 hy (29 + 10 * a) (by omega) (by linarith)
/-- 证明条件 ExplicitInequalitiesEffectiveForm_3。 -/ theorem hstepWide : ExplicitInequalitiesEffectiveForm_3 := by
  intro a G G' hstepA hValueNonneg_35 wide algebra short bound γ α β σ _ _ _ _ den num e u n k d b a' κ E g Q
    r₁ hSqrtEq hn hsize hden hnum hr₁
  classical
  have hF : MonotoneCond a G := hstepA.1
  have hlt : ∀ x, x < G x := nLeAdd hF
  have hmono : Monotone G := hF.1
  have hg1 : 1 ≤ g := by omega
  set r : ℝ := min r₁ 1 with aevalCoeff_6
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hr : 1 ≤ ((Q + 1 : ℕ) : ℝ) * r := by
    push_cast
    rcases min_cases r₁ 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [aevalCoeff_6, h] <;> linarith
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr0 : 0 < r := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Q + 1) : (0 : ℝ) ≤ ((Q + 1 : ℕ) : ℝ))
    linarith
  let _ : Fintype (DegreeCarrier_2 σ κ) :=
    @Fintype.ofFinite _ (Finsupp.finite_of_degree_eq κ).to_subtype
  set m : ℕ := Fintype.card (DegreeCarrier_2 σ κ) with hm
  have hmle : m ≤ (κ + 1) ^ Fintype.card σ := cardBound_64 σ κ
  set c₀ := (algebra d g n k b a' κ E hn).choose with hc₀
  have hMinLeRightEq_2 : c₀ ≤ G (d + g + n + k + b + a' + κ + E) :=
    (algebra d g n k b a' κ E hn).choose_spec.1
  set addSubgroupLam : ℕ := G (d + m) with short3
  have hCLeSetoidSmul : (short d (DegreeCarrier_2 σ κ)).choose ≤ addSubgroupLam :=
    (short d (DegreeCarrier_2 σ κ)).choose_spec.1
  set N₂ : ℕ := G (g + 1) with hN₂
  set W₀ : ℕ := κ * k + addSubgroupLam + 2 with monic36
  set PullBindCond : ℕ := G g * (k + 1) + 2 * d with hSumMemRange
  set T : ℕ := k + b * k + (d + 1 + E) * PullBindCond + 2 * W₀ with hT
  set A : ℕ := c₀ * T + 1 + a' * W₀ + d * a' * W₀ with hA
  set Γ : ℕ → ℕ := fun j => 4 * A * (Q + 1) * (4 * W₀ * d * (Q + 1) + 1) ^ j with hΓ
  have hPullEqSubmodSystem : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j :=
    rangeLeMul_2 A W₀ d (Q + 1) hr
  set rangeAux_120 : ℕ := ∑ j ∈ Finset.range d, Γ j with hRangeEqBy_7
  set K₁ : ℕ := k + d * (2 * PullBindCond + W₀ + m * W₀ + m.factorial) with hK₁
  set k₀ : ℕ := G (d + g + n + k + b + a' + κ + E + rangeAux_120) with hk₀
  set k' : ℕ := k₀ + k + 2 + T + rangeAux_120 + N₂ + K₁ with hk'
  have hValuePos_46 : 0 < k' := by omega
  set ρ' := (wide d (ArithCarrier_2 α β (DegreeCarrier_2 σ κ))
    (β ⊕ Bool ⊕ (DegreeCarrier_2 σ κ) × (DegreeCarrier_2 σ κ)) n (d + 1) k' hn hValuePos_46).choose with hLamBd4
  have hWideEq := (wide d (ArithCarrier_2 α β (DegreeCarrier_2 σ κ))
    (β ⊕ Bool ⊕ (DegreeCarrier_2 σ κ) × (DegreeCarrier_2 σ κ)) n (d + 1) k' hn hValuePos_46).choose_spec.1
  set X : ℕ := d + Fintype.card (ArithCarrier_2 α β (DegreeCarrier_2 σ κ)) +
    Fintype.card (β ⊕ Bool ⊕ (DegreeCarrier_2 σ κ) × (DegreeCarrier_2 σ κ)) + n +
    (d + 1) with hX
  set R : ℕ := 4 * (Q + 1) * (addSubgroupLam + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * (k' + 2) ^ G X with hR
  have isOfOrder5 : R ≤ (Q + 2) ^ G' g := by
    have hsq : 20 * a + 100 ≤ (a + 10) ^ 2 := by nlinarith only [Nat.zero_le (a * a)]
    have hSqrtEqBy_2 : ∀ c, c ≤ 20 * a + 100 → c ≤ (a + 10) ^ 2 := fun c hc => hc.trans hsq
    have hda : d ≤ a := by omega
    have hAdjoinRootEq : Fintype.card σ ≤ a := by omega
    have h01Aux : g ≤ G g := (hlt g).le
    have h12 : G g ≤ G (G g) := (hlt _).le
    have h23 : G (G g) ≤ G (G (G g)) := (hlt _).le
    have hmgAux : m ≤ (g + 2) ^ a := hmle.trans ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) hAdjoinRootEq))
    have hm1 : m ≤ G g := powBoundAux_50 hF hmgAux (hSqrtEqBy_2 _ (by omega))
    have hdm : d + m ≤ G g :=
      powBoundAux_50 hF (addLeMax_18 (by omega) (hda.trans (addLePow_48 (by omega) a)) hmgAux)
        (hSqrtEqBy_2 _ (by omega))
    have hy0 : d + g + n + k + b + a' + κ + E ≤ G g :=
      powBoundAux_50 hF (c := 2) (by nlinarith only [hsize, Nat.zero_le (g * g)]) (hSqrtEqBy_2 _ (by omega))
    have hHmonoEq_8 : addSubgroupLam ≤ G (G g) := hmono hdm
    have hHmonoEq_5 : c₀ ≤ G (G g) := hMinLeRightEq_2.trans (hmono hy0)
    have polynomialEval_19 : G (d + g + n + k + b + a' + κ + E) ≤ G (G g) := hmono hy0
    have hWide_2 : N₂ ≤ G (G g) :=
      hmono (powBoundAux_50 hF (c := 1) (by rw [pow_one]; omega) (hSqrtEqBy_2 _ (by omega)))
    have hX2 : X ≤ G (G g) := by
      refine powBoundAux_50 hF (Z := G g) (c := 3) ?_ (hSqrtEqBy_2 _ (by omega))
      rw [hX]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ← hm]
      have hmm := Nat.mul_le_mul hm1 hm1
      have hca : Fintype.card α ≤ G g := by omega
      have hcb : Fintype.card β ≤ G g := by omega
      have torsionPoints : d ≤ G g := by omega
      have hng : n ≤ G g := by omega
      nlinarith only [hmm, hm1, hca, hcb, torsionPoints, hng]
    have hGX : G X ≤ G (G (G g)) := hmono hX2
    set z := G (G (G g)) with hz
    have hPowBoundEq_2 : 100 ≤ z := powBoundAux_50 hF (Z := G (G g)) (c := 7)
      (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ G (G g) + 2) 7))
      (hSqrtEqBy_2 _ (by omega))
    obtain ⟨S₀, hCard4⟩ : ∃ S, S = 4 * d * A * (4 * W₀ * d + 1) ^ a := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = (S₀ + d + 2) * G (d + g + n + k + b + a' + κ + E) + (k + 2 + T) +
        (S₀ + d + 2) + N₂ + (k + d * (2 * PullBindCond + W₀ + m * W₀ + 1) + m * m) := ⟨_, rfl⟩
    obtain ⟨e₃, hOneBound_34⟩ : ∃ e, e = 4 + 1 + (addSubgroupLam + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1 + (M + 3) * G X) :=
      ⟨_, rfl⟩
    have hPowEqBy_207 : e₃ + 3 ≤ (z + 2) ^ (32 + 10 * a) := by
      rw [hOneBound_34]
      exact logBound_6 hPowBoundEq_2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGX monic36 hSumMemRange hT hA hCard4 hM
    have hitAux : G z ≤ G' g :=
      (Function.monotone_iterate_of_id_le (fun x => (hlt x).le) (by norm_num : 4 ≤ 9) g).trans
        (hstepA.2 g)
    have hfin : e₃ + 3 ≤ G' g := (powBoundAux_50 hF hPowEqBy_207 (hSqrtEqBy_2 _ (by omega))).trans hitAux
    have hB : 2 ≤ Q + 2 := by omega
    have hB1 : 1 ≤ Q + 2 := by omega
    have hQLeB : Q + 1 ≤ (Q + 2) ^ 1 := by rw [pow_one]; omega
    have hRangeEqBy_7 : rangeAux_120 ≤ S₀ * (Q + 1) ^ (d + 1) := by
      have hPowEqBy_211 : ∀ j < d, Γ j ≤ 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) := by
        intro j hj
        have hx : 4 * W₀ * d * (Q + 1) + 1 ≤ (4 * W₀ * d + 1) * (Q + 1) := by
          rw [add_mul, one_mul]
          exact Nat.add_le_add_left (by omega) _
        have h1 : (4 * W₀ * d * (Q + 1) + 1) ^ j ≤ ((4 * W₀ * d + 1) * (Q + 1)) ^ d :=
          (Nat.pow_le_pow_left hx j).trans (Nat.pow_le_pow_right (by positivity) hj.le)
        have h2 : ((4 * W₀ * d + 1) * (Q + 1)) ^ d ≤ (4 * W₀ * d + 1) ^ a * (Q + 1) ^ d := by
          rw [mul_pow]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hda)
        calc Γ j = 4 * A * (Q + 1) * (4 * W₀ * d * (Q + 1) + 1) ^ j := rfl
          _ ≤ 4 * A * (Q + 1) * ((4 * W₀ * d + 1) ^ a * (Q + 1) ^ d) :=
            Nat.mul_le_mul_left _ (h1.trans h2)
          _ = 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) := by ring
      calc rangeAux_120 ≤ ∑ j ∈ Finset.range d, 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) :=
            Finset.sum_le_sum fun j hj => hPowEqBy_211 j (Finset.mem_range.mp hj)
        _ = S₀ * (Q + 1) ^ (d + 1) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hCard4]
            ring
    have he₁ : rangeAux_120 + 2 ≤ (Q + 2) ^ (S₀ + d + 2) := by
      have h1 := hRangeEqBy_7.trans (mulLePow_30 (addLePow_48 hB S₀) (powBoundAux_154 hQLeB (d + 1)))
      have h2 : 2 ≤ (Q + 2) ^ 1 := by rw [pow_one]; omega
      exact xLePow_15 hB1 (addLeMax_18 hB h1 h2) (by omega)
    have hk₀ : k₀ ≤ (Q + 2) ^ ((S₀ + d + 2) * G (d + g + n + k + b + a' + κ + E)) := by
      rw [pow_mul]
      exact (hValueNonneg_35 (d + g + n + k + b + a' + κ + E) rangeAux_120).trans (Nat.pow_le_pow_left he₁ _)
    have hK : K₁ ≤ (Q + 2) ^ (k + d * (2 * PullBindCond + W₀ + m * W₀ + 1) + m * m) := by
      have hf : 1 ≤ m.factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h1 : K₁ ≤ (k + d * (2 * PullBindCond + W₀ + m * W₀ + 1)) * m.factorial := by
        have h2 := Nat.mul_le_mul_left k hf
        have h3 := Nat.mul_le_mul_left (d * (2 * PullBindCond + W₀ + m * W₀)) hf
        rw [hK₁]
        nlinarith only [h2, h3]
      exact h1.trans (mulLePow_30 (addLePow_48 hB _) (factorialLePow_18 hB m))
    have hPowEqBy_204 : k' + 2 ≤ (Q + 2) ^ (M + 3) := by
      have hM2 : S₀ + d + 2 ≤ M := by rw [hM]; omega
      have h1 := xLePow_15 (j := M) hB1 hk₀ (by rw [hM]; omega)
      have h2 := xLePow_15 (j := M) hB1 (addLePow_48 hB (k + 2 + T)) (by rw [hM]; omega)
      have h3 := xLePow_15 hB1 he₁ hM2
      have h4 := xLePow_15 (j := M) hB1 (addLePow_48 hB N₂) (by rw [hM]; omega)
      have h5 := xLePow_15 (j := M) hB1 hK (by rw [hM]; omega)
      have h6Aux := xLePow_15 (j := M) hB1 (show 2 ≤ (Q + 2) ^ 1 by rw [pow_one]; omega) (by omega)
      exact xLePow_28 hB M le_rfl (by rw [hk']; linarith only [h1, h2, h3, h4, h5, h6Aux])
    have hAlgebraMapMemO : R ≤ (Q + 2) ^ (e₃ + 3) := by
      have h1 := xLePow_15 (j := e₃) hB1 (mulLePow_30 (mulLePow_30 (addLePow_48 hB 4) hQLeB)
        (addLePow_48 hB (addSubgroupLam + 1))) (by rw [hOneBound_34]; omega)
      have h2 := xLePow_15 (j := e₃) hB1 (addLePow_48 hB (8 * E * d ^ 2 + 1))
        (by rw [hOneBound_34]; omega)
      have h3 := xLePow_15 (j := e₃) hB1 (mulLePow_30 (addLePow_48 hB (N₂ + 1))
        (powBoundAux_154 hPowEqBy_204 (G X))) (by rw [hOneBound_34]; omega)
      exact xLePow_28 hB e₃ le_rfl ((Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans
        (by linarith only [Nat.zero_le ((Q + 2) ^ e₃)]))
    exact hAlgebraMapMemO.trans (Nat.pow_le_pow_right hB1 hfin)
  have hWide : 0 < R := by rw [hR]; positivity
  have hIdealEqPosOfNeZero : (0 : ℝ) < R := Nat.cast_pos.mpr hWide
  have hCardLeR : (R : ℝ) = 4 * (Q + 1) * (addSubgroupLam + 1) + (8 * E * d ^ 2 + 1) +
      (N₂ + 1) * ((k' : ℝ) + 2) ^ G X := by
    rw [hR]
    push_cast
    ring
  have hPowBound_99 : (0 : ℝ) ≤ (k' : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) k'; linarith
  have hValuePos_38 : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le hWideEq) (pow_nonneg hPowBound_99 _)
  set ρ : ℝ := 1 / R with hρ
  have kAux : 0 < ρ := by rw [hρ]; exact one_div_pos.mpr hIdealEqPosOfNeZero
  have hR₁ : (0 : ℝ) ≤ 4 * (Q + 1) * (addSubgroupLam + 1) := by positivity
  have hR₂ : (0 : ℝ) ≤ 8 * E * d ^ 2 := by positivity
  have hMonoEq_6 : (0 : ℝ) ≤ (N₂ + 1) * ((k' : ℝ) + 2) ^ G X :=
    mul_nonneg (by have := Nat.cast_nonneg (α := ℝ) N₂; linarith) (pow_nonneg hPowBound_99 _)
  have algMap148 : ρ ≤ 1 := by
    rw [hρ, div_le_one hIdealEqPosOfNeZero, hCardLeR]
    linarith
  have algebraMapAux_170 : ρ ≤ r / (4 * (addSubgroupLam + 1)) := by
    rw [hρ, div_le_div_iff₀ hIdealEqPosOfNeZero (by positivity), one_mul]
    have matroidAux_2 : (4 * (Q + 1) * (addSubgroupLam + 1) : ℝ) ≤ R := by rw [hCardLeR]; linarith
    have h1 : r * (4 * (Q + 1) * (addSubgroupLam + 1)) ≤ r * R := mul_le_mul_of_nonneg_left matroidAux_2 hr0.le
    have h2 : (1 : ℝ) ≤ (Q + 1) * r := by exact_mod_cast hr
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * (addSubgroupLam + 1))
    linarith
  have hEqAux_46 : ρ ≤ 1 / (8 * E * d ^ 2 + 1) := by
    rw [hρ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [hCardLeR]
    linarith
  have hWideBound : ρ ≤ ρ' / (N₂ + 1) := by
    rw [hρ, div_le_div_iff₀ hIdealEqPosOfNeZero (by positivity), one_mul]
    have h1 : ((N₂ + 1) * ((k' : ℝ) + 2) ^ G X : ℝ) ≤ R := by rw [hCardLeR]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hValuePos_38.le
    have h3 := mul_le_mul_of_nonneg_left hWideEq (by positivity : (0 : ℝ) ≤ N₂ + 1)
    linarith
  refine ⟨ρ, ?_, wittVectorDivisibility (finrankCastPos finrankFinrankPos arithmeticAux_57) hlt wide algebra
    short bound den num e u hn hg1 (by omega) (by omega) hden hnum hr0 hr1 (min_le_left _ _) hCLeSetoidSmul
    monic36 hSumMemRange hT hA hPullEqSubmodSystem hK₁ le_rfl hValuePos_46 kAux algMap148 algebraMapAux_170 hEqAux_46 hWideBound⟩
  rw [hρ, mul_one_div, le_div_iff₀ hIdealEqPosOfNeZero, one_mul]
  exact_mod_cast isOfOrder5
end Arithmetic.V.SubIffFam
end
end

/- P.M54587 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open APF APF.PPM.WCP MvPolynomial Arithmetic.V Arithmetic.V.FinitePlaceCoreTheory Arithmetic.V.WittTaylorExpansion
  Arithmetic.V.WittTaylorExpansion.EvalAddOfSqEqZeroIdealsTheory Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld
open Arithmetic.submoduleMatrix.Core (BinGauss rowAux)
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
/-- 选取满足所列约束的 ρ。 -/ private theorem monomialEqWittVector (hfix : PrimeMvPolyCond) (hlift : PolyMonicCond_2)
    {γ Φ B : Type} [Fintype Φ] {s : ℕ} (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hH : AevalCondIsUnitCond 𝓜 I) (hC : AevalCondIsUnitCond_2 𝓜 I) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n t : ℕ) (c : γ → WittVector p K) (hn : 0 < n) (hc : AevalCond_2 I c) :
    ∃ ρ : Pt p Φ (psIdl (MatCoeffCarrier K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ smDep p _ K 1 (univSup_7 𝓜 * idlEqP p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : Pt p (Fin s) A) (Θ : WittVector p A)
        (v : Pt p Φ A), IsPointAux 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : ProjH fun _ : Fin s => n, t ≤ idlEqP p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (carrierA : WittVector p A) (v' : Pt p Φ A),
          IsPointAux 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) carrierA v' ∧
          ∀ f, rowAux n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f))) := by
  obtain ⟨fa, fa', fb, ringHomEqMatrix, hC⟩ := hC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  set hDifferentiableAtEqBy := dep4 p (fun _ : Φ => m + 1) K (m + 1) Finset.univ
  have hNatDegreeLeG : Monotone hDifferentiableAtEqBy.F := WVD.monotoneMvP _
  set v₀ : Pt p Φ (MatCoeffCarrier K (m + 1) Φ) := aevalId p (fun _ : Φ => m + 1) K
  set c₀ : γ → WittVector p (MatCoeffCarrier K (m + 1) Φ) :=
    fun g => WittVector.map (algebraMap K (MatCoeffCarrier K (m + 1) Φ)) (c g) with wittVectorAlgebraMap_4
  have hv₀ : ∀ f, v₀ f ∈ (wittVector_33 hDifferentiableAtEqBy m).F 1 := fun f =>
    (depMem3 (p := p) (dep := fun _ : Φ => m + 1) (K := K) (n := m + 1) Finset.univ f m).ofeqA
      (by simp)
  have hc₀ : ∀ g, c₀ g ∈ (wittVector_33 hDifferentiableAtEqBy m).F 1 := fun g =>
    monotoneWittVector_2 hNatDegreeLeG m zero_le_one (WVD.AnalyticAtH.coeffEqSupp (S := MatCoeffCarrier K (m + 1) Φ) (fun x => by
      rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ x) (c g))
  have hT₀ : ∀ i, v₀ (𝓜.fr 𝓜.root i) ∈ (wittVector_33 hDifferentiableAtEqBy m).F 1 := fun i => hv₀ _
  have cardAux_129 : v₀ fa - v₀ fa' ∈ (wittVector_33 hDifferentiableAtEqBy m).F 1 := sub_mem (hv₀ fa) (hv₀ fa')
  have hcoefA : ∀ N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (MatCoeffCarrier K (m + 1) Φ)),
      N ∈ (mvPolyAux_29 (wittVector_33 hDifferentiableAtEqBy m) (fun _ : Unit ⊕ Fin s => 0) 0).F (maxSupportSup 𝓜) →
        ∀ a, WVD.AnalyticAtH hDifferentiableAtEqBy (maxSupportSup 𝓜) m (N.coeff a) := fun N hN a => by
    have := (mvPolyIffCoeff _ _ _ N).1 hN a
    rwa [zero_mul, add_zero] at this
  obtain ⟨η, hη⟩ := hfix p (MatCoeffCarrier K (m + 1) Φ) Unit (Fin s) hDifferentiableAtEqBy m (maxSupportSup 𝓜) t
    (fun _ => mvPolyAux_144 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fa - v₀ fa') (v₀ ringHomEqMatrix)) hNatDegreeLeG
    (fun _ => hcoefA _ (mvPolyMembership_11 𝓜 (wittVector_33 hDifferentiableAtEqBy m) (monotoneWittVector_2 hNatDegreeLeG m) hc₀ hT₀ cardAux_129
      (hv₀ ringHomEqMatrix)))
    (fun _ a ha => mvPolyMembership_10 𝓜 _ _ _ _ a ha)
  obtain ⟨η', existsCongr⟩ := hfix p (MatCoeffCarrier K (m + 1) Φ) Unit (Fin s) hDifferentiableAtEqBy m (maxSupportSup 𝓜) t
    (fun _ => mvPolyAux_152 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fb)) hNatDegreeLeG
    (fun _ => hcoefA _ (mvPolyMembership_9 𝓜 (wittVector_33 hDifferentiableAtEqBy m) (monotoneWittVector_2 hNatDegreeLeG m) hc₀ hT₀ (hv₀ fb)))
    (fun _ a ha => mvPolyMembership_8 𝓜 _ _ _ a ha)
  set isUnitAux_125 := aevalId p (fun _ : Fin s => m + 1) (MatCoeffCarrier K (m + 1) Φ) with aevalEq_911
  set toAffinePoint_15 : WittVector p (MatCoeffCarrier K (m + 1) Φ) →+*
      WittVector p (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1) :=
    WittVector.map C with hWittVectorEqToRingHom
  set ρ : Pt p Φ (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1) := fun f => stabRenaming 𝓜 (toAffinePoint_15 ∘ c₀)
    (fun i => toAffinePoint_15 (v₀ (𝓜.fr 𝓜.root i))) (toAffinePoint_15 (v₀ fa - v₀ fa')) (toAffinePoint_15 (v₀ fb)) (toAffinePoint_15 ∘ v₀) isUnitAux_125
    (η ()) (η' ()) f
    with faAux_2
  refine ⟨ρ, ?_, ?_⟩
  · set Ψ := mvPolyAux_29 hDifferentiableAtEqBy (EvalAddOfSqEqZeroIdealsTheory.depAux_2 p : inrE (fun _ : Fin s => m + 1) → ℕ) (2 * (maxSupportSup 𝓜 : ℤ))
    have hΨ : Monotone Ψ.F := monotoneMvPoly_2 hNatDegreeLeG _ _
    have hC' : ∀ {w γ'}, w ∈ (wittVector_33 hDifferentiableAtEqBy m).F γ' → toAffinePoint_15 w ∈ (wittVector_33 Ψ m).F γ' := fun hw j hj => by
      change (toAffinePoint_15 _).coeff j ∈ Ψ.F _
      rw [hWittVectorEqToRingHom, WittVector.map_coeff]; exact mvPolyMembership_4 _ _ (hw j hj)
    have hWittVectorEq_6 : ∀ i, isUnitAux_125 i ∈ (wittVector_33 Ψ m).F 0 := fun i j hj => by
      have h : (isUnitAux_125 i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by simp [aevalEq_911, aevalId, hj]
      change (isUnitAux_125 i).coeff j ∈ Ψ.F _
      rw [h, zero_mul]
      exact mvPolyMembership_3 hNatDegreeLeG _ (by positivity) _
    have hFaAux_2 : ∀ ζ : Pt p Unit (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m, ∀ J,
        ((ζ ()).coeff j).coeff J ∈ hDifferentiableAtEqBy.F (2 * (maxSupportSup 𝓜 : ℤ) * ∑ k, (domDeg p J k : ℤ))) →
          ζ () ∈ (wittVector_33 Ψ m).F 0 := fun ζ h j hj J => by
      have hs : (∑ k, (domDeg p J k : ℤ)) = (Finsupp.weight (EvalAddOfSqEqZeroIdealsTheory.depAux_2 p) J : ℤ) := by
        rw [← sumEqFinsupp, Nat.cast_sum]
      have := h j hj J
      rw [hs] at this
      simpa using this
    have hWittVectorEq_7 : ∀ f, ρ f ∈ (wittVector_33 Ψ m).F (1 + (supportSup_3 (𝓜.el f) + 1)) := fun f =>
      matrixZModMemSupportSup 𝓜 (wittVector_33 Ψ m) (monotoneWittVector_2 hΨ m) (fun g => hC' (hc₀ g)) (fun i => hC' (hT₀ i))
        (hC' cardAux_129)
        (hC' (hv₀ fb)) (fun f => hC' (hv₀ f)) hWittVectorEq_6 (hFaAux_2 η fun j hj => (hη () j hj).2.1)
        (hFaAux_2 η' fun j hj => (existsCongr () j hj).2.1) f
    set G := depAux_28 p (MatCoeffCarrier K (m + 1) Φ) (Fin s) (m + 1) with circleMapAux_7
    have htop : ∀ w, w ∈ (wittVector_33 (p := p) G m).F 0 := fun w j _ => by
      simpa using pMemDep_2 (w.coeff j)
    set idealWittVector_3 := idealAux_14 (wittVector_33 G m) htop (-1)
    have hIntegerEq_2 : ∀ i, isUnitAux_125 i ∈ idealWittVector_3 := fun i j hj => aevalEqMemDep_2 i hj
    have hFaAux : ∀ ζ : Pt p Unit (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m,
        (ζ ()).coeff j ∈ smDep3 p (fun _ : Fin s => m + 1) (MatCoeffCarrier K (m + 1) Φ) 1 ((p : ℝ) ^ j / p ^ m)) →
          ζ () ∈ idealWittVector_3 := fun ζ h j hj => pMemDep_3 (h j hj)
    have hMulEqMulMem : ∀ f, ρ f ∈ idealWittVector_3 := fun f => matrixZModMemI 𝓜 idealWittVector_3 _ _ _ _ _ hIntegerEq_2
      (hFaAux η fun j hj => (hη () j hj).1) (hFaAux η' fun j hj => (existsCongr () j hj).1) f
    intro f j hj
    have hj' : j ≤ m := Nat.le_of_lt_succ hj
    have hG : ∀ a ∈ ((ρ f).coeff j).support, p ^ j ≤ Finsupp.weight (EvalAddOfSqEqZeroIdealsTheory.depAux_2 p) a := by
      have h1 := hMulEqMulMem f j hj'
      have h2 : (ρ f).coeff j ∈ (WVD.mvP14 (MatCoeffCarrier K (m + 1) Φ) fun v : inrE (fun _ : Fin s => m + 1) =>
          -(EvalAddOfSqEqZeroIdealsTheory.depAux_2 p v : ℤ)).F (-((p ^ j : ℕ) : ℤ)) := by simpa [circleMapAux_7, depAux_28] using h1
      exact (WVD.mvPolyIff_3).1 h2
    have hpj : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
    refine ⟨?_, fun J => ?_⟩
    · by_contra h0
      have := hG 0 (mem_support_iff.2 h0)
      rw [map_zero] at this
      omega
    · by_cases hJA : J ∈ ((ρ f).coeff j).support
      swap
      · rw [notMem_support_iff.1 hJA]; exact zero_mem _
      have hw : ((p ^ j : ℕ) : ℤ) ≤ (Finsupp.weight (EvalAddOfSqEqZeroIdealsTheory.depAux_2 p) J : ℤ) := by
        exact_mod_cast hG J hJA
      have hjd : (supportSup_3 (𝓜.el f) : ℤ) ≤
          (Finset.univ.sup fun f => supportSup_3 (𝓜.el f) : ℕ) := by
        exact_mod_cast Finset.le_sup (f := fun f => supportSup_3 (𝓜.el f)) (Finset.mem_univ f)
      have hmem : ((ρ f).coeff j).coeff J ∈
          hDifferentiableAtEqBy.F ((univSup_7 𝓜 * Finsupp.weight (EvalAddOfSqEqZeroIdealsTheory.depAux_2 p) J : ℕ) : ℤ) := by
        refine hNatDegreeLeG ?_ (hWittVectorEq_7 f j hj' J)
        push_cast at hw ⊢
        simp only [univSup_7]
        push_cast
        have e1 := mul_le_mul_of_nonneg_left hw
          (by positivity : (0 : ℤ) ≤ (supportSup_3 (𝓜.el f) : ℤ) + 2)
        have e2 := mul_le_mul_of_nonneg_right (by linarith : (supportSup_3 (𝓜.el f) : ℤ) + 2 ≤
          ((Finset.univ.sup fun f => supportSup_3 (𝓜.el f) : ℕ) : ℤ) + 2)
          (by positivity : (0 : ℤ) ≤ (Finsupp.weight (EvalAddOfSqEqZeroIdealsTheory.depAux_2 p) J : ℤ))
        nlinarith
      have hValEqBy_2 := (WVD.mvPolyIffPolyCond (w := dep3 p (m + 1) (Finset.univ : Finset Φ))).1 hmem
      rw [smDep, mem_restrictSupport_iff]
      intro a ha
      have h1 := hValEqBy_2 a (Finset.mem_coe.1 ha)
      have h2 := finsuppEqPow (p := p) (dep := fun _ : Φ => m + 1) (n := m + 1) (fun _ => le_rfl)
        Finset.univ a
      have h3 := powEqFinsupp (p := p) J
      have hind : valLtOne2 (Finset.univ : Finset Φ) = 1 := funext fun l => by simp [valLtOne2]
      rw [hind] at h2
      change idlEqP p 1 a ≤ (univSup_7 𝓜 : ℝ) * idlEqP p 1 J
      have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
      have h4 : (Finsupp.weight (dep3 p (m + 1) (Finset.univ : Finset Φ)) a : ℝ) ≤
          univSup_7 𝓜 * (Finsupp.weight (EvalAddOfSqEqZeroIdealsTheory.depAux_2 p) J : ℝ) := by exact_mod_cast h1
      have h5 : idlEqP p 1 a * (p : ℝ) ^ (m + 1) ≤
          ((univSup_7 𝓜 : ℝ) * idlEqP p 1 J) * (p : ℝ) ^ (m + 1) := by
        rw [← h2, mul_assoc, h3]
        have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        nlinarith
      exact le_of_mul_le_mul_right h5 hpn
  · intro A _ _ T ε Θ v hP hε
    rcases subsingleton_or_nontrivial A with hA | hA
    · have : Subsingleton (WittVector p A) :=
        ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
      exact ⟨Θ, v,
        ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
        fun _ _ _ => Subsingleton.elim _ _⟩
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    set isAdicIdeal2 : γ → WittVector p A := fun g => WittVector.map (algebraMap K A) (c g) with hCNotMemAdjoin
    set aevalEqEval_4 : MatCoeffCarrier K (m + 1) Φ →+* A := (ev K (fun _ : Φ => m + 1) v).toRingHom with hMulEqMapMul_3
    set E : (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1) →+* A :=
      eval₂Hom aevalEqEval_4 fun x => (ε x.1.1).coeff x.1.2 with hE
    set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
    have hsatAux : AevalCond_2 I isAdicIdeal2 := fun q hq => by
      have h := congrArg (WittVector.map (algebraMap K A)) (hc q hq)
      rw [map_zero] at h
      rw [← h, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom,
        RingHom.ext_int ((WittVector.map (algebraMap K A)).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
    obtain ⟨-, hinv, oneLeExpExp, -, -⟩ := hH (WittVector p A) isAdicIdeal2 T Θ v hsatAux hP.1 hP.2.1 hP.2.2
    obtain ⟨hPowEqMulLeMulOfNonnegRight, hb, he⟩ := hC (WittVector p A) isAdicIdeal2 T Θ v hsatAux hP.1 hP.2.1 hP.2.2
    have s1 : ∀ w, WittVector.map E (toAffinePoint_15 w) = WittVector.map aevalEqEval_4 w := fun w =>
      WittVector.ext fun j => by simp [hE, hWittVectorEqToRingHom, WittVector.map_coeff]
    have s2 : ∀ g, WittVector.map aevalEqEval_4 (c₀ g) = isAdicIdeal2 g := fun g =>
      WittVector.ext fun j => by simp [wittVectorAlgebraMap_4, hCNotMemAdjoin, hMulEqMapMul_3, WittVector.map_coeff]
    have s3A : ∀ f, tr (WittVector.map aevalEqEval_4 (v₀ f)) = tr (v f) := fun f =>
      wittVecE2 (K := K) (dep := fun _ : Φ => m + 1) v f
    have s4A : ∀ i, tr (WittVector.map E (isUnitAux_125 i)) = tr (ε i) := fun i =>
      wittVectorEq_10 aevalEqEval_4 ε i
    have synthInstanceCheckSynthOrder : tr (v fa) - tr (v fa') = tr Θ := by rw [← map_sub, hPowEqMulLeMulOfNonnegRight]
    have hkill : ∀ P ∈ smDep3 p (fun _ : Fin s => m + 1) (MatCoeffCarrier K (m + 1) Φ) 1 t, E P = 0 :=
        fun P hP => by
      rw [P.as_sum, map_sum]
      refine Finset.sum_eq_zero fun J hJA => ?_
      have hdegAux : (t : ℝ) ≤ idlEqP p 1 J := ((mem_restrictSupport_iff _).1 hP) (Finset.mem_coe.2 hJA)
      have h0 := hε J hdegAux
      simp only [ev, aeval_monomial, map_one, one_mul] at h0
      rw [hE, eval₂Hom_monomial, h0, mul_zero]
    have isNilpotentAux_21 : ∀ x : inrE (fun _ : Fin s => m + 1), IsNilpotent ((ε x.1.1).coeff x.1.2) :=
      isNilpotentCoeff (K := K) ε hε
    have hSupportDistinct : ∀ P : psIdl (MatCoeffCarrier K (m + 1) Φ) (fun _ : Fin s => m + 1), (∀ a ∈ P.support, a ≠ 0) →
        IsNilpotent (E P) := fun P hP => by
      have hspanA : P ∈ Ideal.span (X '' Set.univ) := mem_ideal_span_X_image.2 fun a ha => by
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (hP a ha)
        exact ⟨i, Set.mem_univ _, by simpa using hi⟩
      have hle : Ideal.span (X '' Set.univ) ≤ (nilradical A).comap E :=
          Ideal.span_le.2 fun _ ⟨x, _, hx⟩ => by
        rw [← hx]
        change E (X x) ∈ nilradical A
        rw [hE, eval₂Hom_X']
        exact mem_nilradical.2 (isNilpotentAux_21 x)
      exact mem_nilradical.1 (hle hspanA)
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have isNilpotentCoeff_2 : IsNilpotent ((WittVector.map E (η ())).coeff 0) := by
      rw [WittVector.map_coeff]
      refine hSupportDistinct _ fun a ha h0 => ?_
      have h := ((mem_restrictSupport_iff _).1 (hη () 0 (Nat.zero_le m)).1) (Finset.mem_coe.2 ha)
      subst h0
      have hd0Aux : idlEqP p 1 (0 : ProjH fun _ : Fin s => m + 1) = 0 := by simp [idlEqP]
      have : (0 : ℝ) < (p : ℝ) ^ 0 / p ^ m := div_pos (by simp) (pow_pos hp0 m)
      simp only [Set.mem_ofPred_eq, hd0Aux] at h
      linarith
    have hSubmodMatrixEqBy : ∀ (ζ : Pt p Unit (psIdl (MatCoeffCarrier K (m + 1) Φ) fun _ : Fin s => m + 1))
        (N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (MatCoeffCarrier K (m + 1) Φ))),
        (∀ j ≤ m, (ζ () - eval₂ toAffinePoint_15 (Sum.elim ζ isUnitAux_125) N).coeff j ∈ smDep3 p _ (MatCoeffCarrier K (m + 1) Φ) 1 t) →
          tr (WittVector.map E (ζ ())) =
            eval₂Hom ((tr.comp (WittVector.map E)).comp toAffinePoint_15)
              (fun i => (tr.comp (WittVector.map E)) (Sum.elim ζ isUnitAux_125 i)) N :=
      fun ζ N h => by
        have h1 : tr (WittVector.map E (ζ () - eval₂ toAffinePoint_15 (Sum.elim ζ isUnitAux_125) N)) = tr 0 :=
          WVD.wittIffCoeff.2 fun j hj => by
            rw [WittVector.map_coeff, WittVector.zero_coeff]; exact hkill _ (h j hj)
        rw [map_sub, map_sub, map_zero, sub_eq_zero] at h1
        rw [h1, ← comp_eval₂Hom]
        rfl
    have algebraMapAux_165 : tr (WittVector.map E (η ())) = tr (-v ringHomEqMatrix * (evalDerivation isAdicIdeal2 (fun i => T i + ε i)
        (Θ + WittVector.map E (η ())) 𝓜.W - evalDerivation isAdicIdeal2 T Θ 𝓜.W -
        evalDerivation isAdicIdeal2 T Θ (Polynomial.derivative 𝓜.W) * WittVector.map E (η ()))) := by
      rw [hSubmodMatrixEqBy η _ fun j hj => (hη () j hj).2.2, evalEqMatrix_2]
      simp only [map_mul, map_neg, map_sub, map_add, elimEq, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, s3A, s4A, oneLeExpExp, synthInstanceCheckSynthOrder]
    have hWittVectorEqDerivation : tr (WittVector.map E (η' ())) = tr (-v fb * (derivationAux_2 isAdicIdeal2 (fun i => T i + ε i) 𝓜.dl -
        derivationAux_2 isAdicIdeal2 T 𝓜.dl) * (v fb + WittVector.map E (η' ()))) := by
      rw [hSubmodMatrixEqBy η' _ fun j hj => (existsCongr () j hj).2.2, evalEqDerivation_2]
      simp only [map_mul, map_neg, map_sub, map_add, wittVectorEqDerivation, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, s3A, s4A, oneLeExpExp]
    have hMem_27 : ∀ f, tr (WittVector.map E (ρ f)) = tr (stabRenaming 𝓜 isAdicIdeal2 T Θ (v fb) v ε
        (WittVector.map E (η ())) (WittVector.map E (η' ())) f) := fun f => by
      simp only [faAux_2, matrixZModEq_7, Function.comp_def, s1, s2, s3A, s4A, oneLeExpExp, map_sub, synthInstanceCheckSynthOrder]
    obtain ⟨carrierA, v', hP', hEqAux⟩ := existsWittVectorIsPoint 𝓜 hlift m fb ringHomEqMatrix hP hinv hb he
      (fun i => isNilpotentAux_21 ⟨(i, 0), Nat.succ_pos m⟩) isNilpotentCoeff_2 algebraMapAux_165 hWittVectorEqDerivation
    refine ⟨carrierA, v', hP', fun f => ?_⟩
    have h := hEqAux f
    rw [addIffWittVector] at h ⊢
    rw [h, map_mul, map_mul, map_add, map_add, map_one, hMem_27]
/-- 证明 supportSup_3 a ≤ 2 * g。 -/ private theorem mulBoundAux_67 {σ : Type} {g : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (h : NatDegreeBddDegreeCond g a) : supportSup_3 a ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have h1 := (h.2 k).1
    have h2 := Polynomial.le_natDegree_of_mem_supp k hk
    have h3 := h.1
    omega
/-- 估计 supportSup_3 (Polynomial.derivative a) 的上界。 -/ private theorem polynomialLeMul_2 {σ : Type} {g : ℕ}
    {a : Polynomial (MvPolynomial σ ℤ)} (h : NatDegreeBddDegreeCond g a) :
    supportSup_3 (Polynomial.derivative a) ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have hNeA : a.coeff (k + 1) ≠ 0 := fun h0 => by
      simp [Polynomial.mem_support_iff, Polynomial.coeff_derivative, h0] at hk
    have h1 : ((Polynomial.derivative a).coeff k).totalDegree ≤ g := by
      rw [Polynomial.coeff_derivative]
      refine (totalDegree_mul _ _).trans ?_
      have : ((k : MvPolynomial σ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
      rw [this, totalDegree_C, add_zero]
      exact (h.2 (k + 1)).1
    have h2 := Polynomial.le_natDegree_of_ne_zero hNeA
    have h3 := h.1
    omega
/-- 证明 univSup_7 𝓜 ≤ 6 * g + 6。 -/ private theorem addBound_97 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s g : ℕ}
    {𝓜 : BinGauss γ s Φ B} (h : CardBddDegreeCond g 𝓜) : univSup_7 𝓜 ≤ 6 * g + 6 := by
  obtain ⟨-, hdl, hW, hOneEq_13, -⟩ := h
  have he : Finset.univ.sup (fun f => supportSup_3 (𝓜.el f)) ≤ 2 * g :=
    Finset.sup_le fun f _ => mulBoundAux_67 (hOneEq_13 f)
  have hf : maxSupportSup 𝓜 ≤ 2 * g + 2 := by
    have := mulBoundAux_67 hW
    have := polynomialLeMul_2 hW
    have := hdl.1
    simp only [maxSupportSup]
    omega
  simp only [univSup_7]
  omega
/-- 证明 6 * g + 6 ≤ G' g。 -/ private theorem addBound_89 {a : ℕ} {G G' : ℕ → ℕ} (hG : MatIsSymmCases a G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  obtain ⟨⟨hmono, hcastAux⟩, hitAux⟩ := hG
  have toIntegerAux : ∀ b, (b + 2) ^ 3 ≤ G b := fun b => by
    refine le_trans ?_ (hcastAux b)
    have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
    calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
  have hle : ∀ b, b ≤ G b := fun b =>
    (le_trans (by omega) (Nat.le_self_pow (by norm_num) (b + 2))).trans (toIntegerAux b)
  have hPowEqHmono : G^[1] g ≤ G^[9] g := hmono.monotone_iterate_of_le_map (hle g) (by norm_num)
  have aevalEqEvalEval : 6 * g + 6 ≤ (g + 2) ^ 3 := by
    ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  calc 6 * g + 6 ≤ (g + 2) ^ 3 := aevalEqEvalEval
    _ ≤ G g := toIntegerAux g
    _ = G^[1] g := rfl
    _ ≤ G^[9] g := hPowEqHmono
    _ ≤ G' g := hitAux g
/-- 证明在放宽增长界后成立的估计。 -/ theorem HeightResidueShortCoversData.addBoundNatDegree : IntermediateFieldSubmodMatrixData ModelIdealCond := by
  intro a G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨univSup_7 𝓜, (addBound_97 hB).trans (addBound_89 hG g),
    monomialEqWittVector hsuppWittVector PolyMonicCond_2.natDegreeAux 𝓜 I hH hC⟩
end Arithmetic.V.SubIffFam
end
end

/- P.M61476 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.UniformlyEncardCond Arithmetic.V.UniformlyEncardCond.HasseDerivOneHasseDerivMapTheory
open Fintype (card)
section Size
variable {ι : Type}
/-- 取值为 ∑ a ∈ P.support, (P.coeff a).natAbs。 -/ private def supportCoeff_2 (P : MvPolynomial ι ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs
/-- 给出 supportCoeff_2 P 的等价表达式。 -/ private theorem supportCoeffEqCoeff_5 {P : MvPolynomial ι ℤ} {s : Finset (ι →₀ ℕ)}
    (h : P.support ⊆ s) : supportCoeff_2 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]
/-- 估计 supportCoeff_2 (P + Q) 的上界。 -/ private theorem supportCoeffBound_6 (P Q : MvPolynomial ι ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  rw [supportCoeffEqCoeff_5 support_add,
    supportCoeffEqCoeff_5 (show P.support ⊆ P.support ∪ Q.support from Finset.subset_union_left),
    supportCoeffEqCoeff_5 (show Q.support ⊆ P.support ∪ Q.support from Finset.subset_union_right),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
/-- 估计 supportCoeff_2 (∑ i ∈ s, f i) 的上界。 -/ private theorem supportCoeffBound_4 {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι ℤ) :
    supportCoeff_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff_2]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_6 _ _).trans (by omega)
/-- 证明 supportCoeff_2 (monomial a c) ≤ c.natAbs。 -/ private theorem supportCoeffLeNatAbs_2 (a : ι →₀ ℕ) (c : ℤ) : supportCoeff_2 (monomial a c) ≤ c.natAbs := by
  classical
  rw [supportCoeffEqCoeff_5 support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp
/-- 估计 supportCoeff_2 (P * Q) 的上界。 -/ private theorem supportCoeffBound_8 (P Q : MvPolynomial ι ℤ) :
    supportCoeff_2 (P * Q) ≤ supportCoeff_2 P * supportCoeff_2 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    simp only [Finset.sum_mul_sum, monomial_mul_monomial]
  rw [h]
  refine (supportCoeffBound_4 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => (supportCoeffBound_4 _ _).trans
    (Finset.sum_le_sum fun b _ => (supportCoeffLeNatAbs_2 _ _).trans (Int.natAbs_mul _ _).le)).trans ?_
  rw [supportCoeff_2, supportCoeff_2, Finset.sum_mul_sum]
/-- 证明 P 满足规模界 b。 -/ private theorem boundedDegree {a b : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA a P) (h : a ≤ b) :
    BddDegA b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩
/-- 证明 (0 : MvPolynomial ι ℤ) 满足规模界 a。 -/ private theorem boundedDegreeMvPoly_3 (a : ℕ) : BddDegA a (0 : MvPolynomial ι ℤ) := by
  simp [BddDegA]
/-- 证明总次数与系数绝对值之和的界。 -/ private theorem boundedDegreeMvPoly_4 {a : ℕ} {n : ℤ} (h : n.natAbs ≤ 2 ^ a) :
    BddDegA a (C n : MvPolynomial ι ℤ) := by
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  have := (supportCoeffLeNatAbs_2 (0 : ι →₀ ℕ) n).trans h
  rwa [← C_apply] at this
/-- 证明 (1 : MvPolynomial ι ℤ) 满足规模界 0。 -/ private theorem boundedDegreeMvPoly_2 : BddDegA 0 (1 : MvPolynomial ι ℤ) := by
  simpa using boundedDegreeMvPoly_4 (ι := ι) (a := 0) (n := 1) (by norm_num)
/-- 证明总次数与系数绝对值之和的界。 -/ private theorem boundedDegreeMvPoly (i : ι) : BddDegA 1 (X i : MvPolynomial ι ℤ) := by
  refine ⟨(totalDegree_X i).le, ?_⟩
  have := supportCoeffLeNatAbs_2 (Finsupp.single i 1) (1 : ℤ)
  rw [← X_pow_eq_monomial, pow_one] at this
  exact this.trans (by norm_num)
/-- 证明 (-P) 满足规模界 a。 -/ private theorem boundedDegree_5 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA a P) : BddDegA a (-P) := by
  simpa [BddDegA, support_neg, totalDegree_neg] using hP
/-- 证明 (P * Q) 满足规模界 (a + b)。 -/ private theorem boundedDegree_3 {a b : ℕ} {P Q : MvPolynomial ι ℤ} (hP : BddDegA a P)
    (hQ : BddDegA b Q) : BddDegA (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (supportCoeffBound_8 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩
/-- 归纳得 (P ^ k) 满足规模界 (k * a)。 -/ private theorem boundedDegree_4 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA a P) (k : ℕ) :
    BddDegA (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using boundedDegreeMvPoly_2
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact boundedDegree_3 ih hP
/-- 归纳得 (∏ i ∈ s, f i) 满足规模界 (∑ i ∈ s, b i)。 -/ private theorem boundedDegreeMembership_3 {κ : Type*} (s : Finset κ) {b : κ → ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, BddDegA (b i) (f i)) : BddDegA (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boundedDegreeMvPoly_2
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact boundedDegree_3 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 证明 (∑ i ∈ s, f i) 满足规模界 (a + c)。 -/ private theorem boundedDegreeMembership_2 {κ : Type*} (s : Finset κ) {a c : ℕ} {f : κ → MvPolynomial ι ℤ}
    (h : ∀ i ∈ s, BddDegA a (f i)) (hs : s.card ≤ 2 ^ c) : BddDegA (a + c) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i hi => (h i hi).1.trans le_self_add), ?_⟩
  calc supportCoeff_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_2 (f i) := supportCoeffBound_4 _ _
    _ ≤ s.card • 2 ^ a := Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2
    _ ≤ 2 ^ (a + c) := by
      rw [smul_eq_mul, pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ hs
/-- 证明 (rename f P) 满足规模界 a。 -/ private theorem boundedDegreeRename {κ : Type} {a : ℕ} {P : MvPolynomial ι ℤ} {f : ι → κ}
    (hf : Function.Injective f) (hP : BddDegA a P) : BddDegA a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, Eq.trans_le ?_ hP.2⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]
/-- 证明 P.support.card ≤ 2 ^ a。 -/ private theorem supportLeTotalDegree {a : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA a P) :
    P.support.card ≤ 2 ^ a := by
  refine le_trans ?_ hP.2
  simpa using Finset.card_nsmul_le_sum P.support (fun s => (P.coeff s).natAbs) 1
    fun s hs => Int.natAbs_pos.mpr (mem_support_iff.mp hs)
/-- 证明 (P.coeff s).natAbs ≤ 2 ^ a。 -/ private theorem coeffLeSupport {a : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA a P)
    {s : ι →₀ ℕ} (hs : s ∈ P.support) : (P.coeff s).natAbs ≤ 2 ^ a :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs).trans hP.2
end Size
section cardinalAux_3
variable {ι : Type}
/-- 证明外层次数与各系数的规模界。 -/ private theorem boundedDegree_7 {a b : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : NatDegreeBddDegreeCond a q) (h : a ≤ b) : NatDegreeBddDegreeCond b q :=
  ⟨hq.1.trans h, fun k => boundedDegree (hq.2 k) h⟩
/-- 证明外层次数与各系数的规模界。 -/ private theorem polynomialAux_9 {a : ℕ} {P : MvPolynomial ι ℤ} (hP : BddDegA a P) :
    NatDegreeBddDegreeCond a (Polynomial.C P) := by
  refine ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [hP, boundedDegreeMvPoly_3 _]
/-- 证明外层次数与各系数的规模界。 -/ private theorem effectiveFormPoly {a : ℕ} (h : 1 ≤ a) :
    NatDegreeBddDegreeCond a (Polynomial.X : Polynomial (MvPolynomial ι ℤ)) := by
  refine ⟨by rw [Polynomial.natDegree_X]; exact h, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  exacts [boundedDegree boundedDegreeMvPoly_2 (Nat.zero_le _), boundedDegreeMvPoly_3 _]
/-- 证明外层次数与各系数的规模界。 -/ private theorem polynomialHasseDeriv_2 {a : ℕ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : NatDegreeBddDegreeCond a q) (j : ℕ) : NatDegreeBddDegreeCond (2 * a) (Polynomial.hasseDeriv j q) := by
  refine ⟨(Polynomial.natDegree_hasseDeriv_le q j).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.hasseDeriv_coeff]
  by_cases hk : k + j ≤ q.natDegree
  · rw [← map_natCast (C : ℤ →+* MvPolynomial ι ℤ), two_mul]
    refine boundedDegree_3 (boundedDegreeMvPoly_4 ?_) (hq.2 _)
    simpa using (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (hk.trans hq.1))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    exact boundedDegreeMvPoly_3 _
/-- 证明关于多项式取值的条件。 -/ private theorem mvPolyEqProd {R : Type} [CommRing R] {N : ℕ} (τ : MvPolynomial (Fin N) ℤ)
    (c : Fin N → R) (k : ℕ) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).coeff k =
      ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : R) * ∏ j, c j ^ s j := by
  rw [aeval_def, eval₂_eq', Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : algebraMap ℤ (Polynomial R) (τ.coeff s) *
      ∏ j, (Polynomial.C (c j) * Polynomial.X) ^ s j =
      Polynomial.C ((τ.coeff s : R) * ∏ j, c j ^ s j) * Polynomial.X ^ ∑ j, s j := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_prod,
      map_pow, map_intCast, eq_intCast, mul_assoc]
  rw [h, Polynomial.coeff_C_mul_X_pow]
/-- 证明 ∑ j, s j ≤ τ.totalDegree。 -/ private theorem sumLeTotalDegree {N : ℕ} {τ : MvPolynomial (Fin N) ℤ} {s : Fin N →₀ ℕ}
    (hs : s ∈ τ.support) : ∑ j, s j ≤ τ.totalDegree := by
  rw [← Finsupp.sum_fintype s (fun _ e => e) fun _ => rfl]
  exact le_totalDegree hs
/-- 以 τ.totalDegree 作为多项式次数的上界。 -/ private theorem aevalLeTotalDegree_4 {R : Type} [CommRing R] {N : ℕ}
    (τ : MvPolynomial (Fin N) ℤ) (c : Fin N → R) :
    (aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ).natDegree ≤ τ.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [mvPolyEqProd]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Finset.mem_filter] at hs
  have := sumLeTotalDegree hs.1
  omega
/-- 证明总次数与系数绝对值之和的界。 -/ private theorem boundedDegreeMemRange {N g b e : ℕ} {τ : MvPolynomial (Fin N) ℤ}
    {c : Fin N → MvPolynomial ι ℤ} {w : MvPolynomial ι ℤ} {q : Polynomial (MvPolynomial ι ℤ)}
    (hq : q = aeval (fun j => Polynomial.C (c j) * Polynomial.X) τ) (hτ : BddDegA g τ)
    (hc : ∀ j, BddDegA b (c j)) (hw : BddDegA e w) :
    BddDegA (g + g * b + g + g * e + g)
      (∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * w ^ (q.natDegree - k)) := by
  have hm : q.natDegree ≤ g := hq ▸ (aevalLeTotalDegree_4 τ c).trans hτ.1
  have hcoeff : ∀ k,
      q.coeff k = ∑ s ∈ τ.support with k = ∑ j, s j, (τ.coeff s : _) * ∏ j, c j ^ s j :=
    fun k => by subst hq; exact mvPolyEqProd τ c k
  refine boundedDegreeMembership_2 _ (fun k _ => boundedDegree_3 ?_ (boundedDegree (boundedDegree_4 hw _)
    (Nat.mul_le_mul_right _ (by omega)))) ((Finset.card_range _).trans_le
      ((Nat.add_le_add_right hm 1).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)))
  rw [hcoeff]
  refine boundedDegreeMembership_2 _ (fun s hs => ?_)
    ((Finset.card_filter_le _ _).trans (supportLeTotalDegree hτ))
  have hs' := (Finset.mem_filter.mp hs).1
  rw [← map_intCast (C : ℤ →+* MvPolynomial ι ℤ)]
  refine boundedDegree_3 (boundedDegreeMvPoly_4 (coeffLeSupport hτ hs')) (boundedDegree
    (boundedDegreeMembership_3 _ fun j _ => boundedDegree_4 (hc j) (s j)) ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((sumLeTotalDegree hs').trans hτ.1)
end cardinalAux_3
section Cover
variable {γ σ ν ζ φ : Type}
/-- 证明单射性。 -/ private theorem injectiveAux_61 :
    Function.Injective (Sum.map id (Sum.map id some) : γ ⊕ (σ ⊕ ν) → γ ⊕ (σ ⊕ Option ν)) :=
  Function.injective_id.sumMap (Function.injective_id.sumMap (Option.some_injective _))
/-- 证明 (mvPId12 γ σ ν P) 满足规模界 a。 -/ private theorem boundedDegree_32 {a : ℕ} {P : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ} (hP : BddDegA a P) :
    BddDegA a (mvPId12 γ σ ν P) :=
  boundedDegreeRename injectiveAux_61 hP
/-- 证明 (mvPolyAux_212 q) 满足规模界 (3 * a)。 -/ private theorem boundedDegreeMvPoly_18 {a : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)}
    (hq : NatDegreeBddDegreeCond a q) : BddDegA (3 * a) (mvPolyAux_212 q) := by
  rw [mvPolyAux_212, q.as_sum_range' (a + 1) (by have := hq.1; omega), Polynomial.eval₂_finsetSum]
  refine boundedDegree (boundedDegreeMembership_2 _ (a := 2 * a) (c := a) (fun k hk => ?_)
    ((Finset.card_range _).trans_le (Nat.succ_le_of_lt Nat.lt_two_pow_self))) (by omega)
  rw [Polynomial.eval₂_monomial]
  have := Finset.mem_range.mp hk
  exact boundedDegree (boundedDegree_3 (boundedDegree_32 (hq.2 k)) (boundedDegree_4 (boundedDegreeMvPoly _) k)) (by omega)
variable [Fintype φ]
/-- 证明条件 BddDegreeCond_2。 -/ private theorem natDegreeZeroLe (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (M : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ) {g : ℕ} (hg : M + card φ ≤ g)
    (h𝒜 : BddDegreeCond_2 g 𝒜) (hτ : BddDegA g τ) : BddDegreeCond_2 (40 * (g + 1) ^ 3) (algMap 𝒜 M τ) := by
  obtain ⟨hD, hW, hz, hβ⟩ := h𝒜
  have hN : 𝒜.W.natDegree ≤ g := hW.1
  have hg2 := Nat.zero_le (g ^ 2)
  have hg3 := Nat.zero_le (g ^ 3)
  have hH : ∀ q : Polynomial (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ), NatDegreeBddDegreeCond g q →
      ∀ j, BddDegA (6 * g) (mvPolyAux_212 (Polynomial.hasseDeriv j q)) :=
    fun q hq j => boundedDegree (boundedDegreeMvPoly_18 (polynomialHasseDeriv_2 hq j)) (by omega)
  have hd : BddDegA (6 * g) (mvPolyAux_106 𝒜) := by
    rw [mvPolyAux_106, ← Polynomial.hasseDeriv_one]
    exact hH _ hW 1
  have hAlgebraMapCoeff : BddDegA (6 * g) (mvPolyAux_212 𝒜.W) := boundedDegree (boundedDegreeMvPoly_18 hW) (by omega)
  have hpowA : ∀ {P : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ} {k : ℕ}, BddDegA (6 * g) P → k ≤ g →
      BddDegA (6 * g * g) (P ^ k) := fun hP hk =>
    boundedDegree (boundedDegree_4 hP _) (by nlinarith [Nat.mul_le_mul_right (6 * g) hk])
  have hnum : ∀ j, BddDegA (6 * g + 6 * g * g) (mvPolyAux_218 𝒜 j) := fun j => by
    have h1 : BddDegA 0 ((-1 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ) ^ (𝒜.W.natDegree - j)) :=
      boundedDegree (boundedDegree_4 (boundedDegree_5 boundedDegreeMvPoly_2) _) (by simp)
    unfold mvPolyAux_218
    exact boundedDegree (boundedDegree_3 (boundedDegree_3 h1 (hH _ hW _)) (hpowA hAlgebraMapCoeff (by omega)))
      (by nlinarith)
  have hc : ∀ j : Fin 𝒜.W.natDegree,
      BddDegA (12 * g * (g + 1)) (mvPolyAux_218 𝒜 j * mvPolyAux_106 𝒜 ^ (j : ℕ)) := fun j =>
    boundedDegree (boundedDegree_3 (hnum j) (hpowA hd (by have := j.isLt; omega))) (by nlinarith)
  have hw : BddDegA (6 * g * g) (mvPolyAux_106 𝒜 ^ 𝒜.W.natDegree) := hpowA hd hN
  have hUnfoldE : BddDegA (18 * (g + 1) ^ 3) (mvPolyAux_213 𝒜 τ) := by
    rw [mvPolyAux_213]
    exact boundedDegree (boundedDegreeMemRange rfl hτ hc hw) (by nlinarith)
  have hm : (mvPolyAux_226 𝒜 τ).natDegree ≤ g :=
    (aevalLeTotalDegree_4 τ fun j => mvPolyAux_218 𝒜 j * mvPolyAux_106 𝒜 ^ (j : ℕ)).trans hτ.1
  have hprodA : ∀ s : Finset φ, BddDegA (6 * g * g) (∏ f ∈ s, mvPolyAux_212 (𝒜.β f)) := fun s => by
    refine boundedDegree (boundedDegreeMembership_3 s fun f _ => boundedDegreeMvPoly_18 (hβ f)) ?_
    have : s.card ≤ g := (Finset.card_le_univ s).trans (by omega)
    rw [Finset.sum_const, smul_eq_mul]
    nlinarith [Nat.mul_le_mul_right (3 * g) this]
  have hbeta : BddDegA (6 * g * g) (mvPolyAux_285 𝒜) := hprodA _
  have hK : eeA 𝒜 M ≤ 2 * g + 1 := by unfold eeA; omega
  have hFinrankLeFactorial : ∀ k ≤ eeA 𝒜 M, BddDegA (6 * g * (2 * g + 1)) (mvPolyAux_106 𝒜 ^ k) := fun k hk =>
    boundedDegree (boundedDegree_4 hd k) (by nlinarith [Nat.mul_le_mul_right (6 * g) (hk.trans hK)])
  have hDi : BddDegA g (mvPId12 γ σ ν 𝒜.D) := boundedDegree_32 hD
  refine ⟨?_, effectiveFormPoly (by nlinarith), fun f w => polynomialAux_9 ?_, fun f => polynomialAux_9 ?_⟩
  · exact boundedDegree (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 hDi (hFinrankLeFactorial _ le_rfl)) hbeta) hUnfoldE)
      (by nlinarith)
  · rcases w with j | ⟨_ | i, j⟩ | ⟨⟩ <;> simp only [ackBd]
    · exact boundedDegree (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 hDi
        (hFinrankLeFactorial _ (Nat.sub_le _ _))) hbeta) hUnfoldE) (hnum j)) (by nlinarith)
    · exact boundedDegree (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 hDi
        (hFinrankLeFactorial _ (Nat.sub_le _ _))) (hprodA _)) hUnfoldE) (hH _ (hβ f) j))
        (hpowA (boundedDegree_5 hAlgebraMapCoeff) (by have := j.isLt; omega))) (by nlinarith)
    · exact boundedDegree (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3
        (hFinrankLeFactorial _ (Nat.sub_le _ _)) hbeta) hUnfoldE) (hH _ (hz f i) j))
        (hpowA (boundedDegree_5 hAlgebraMapCoeff) (by have := j.isLt; omega))) (by nlinarith)
    · exact boundedDegree (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 hDi (hFinrankLeFactorial _ le_rfl)) hbeta)
        (boundedDegree_4 hw _)) (by nlinarith [Nat.mul_le_mul_right (6 * g * g) hm])
  · exact boundedDegree (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (hFinrankLeFactorial _ le_rfl) hbeta) hUnfoldE)
      (boundedDegreeMvPoly_18 (hβ f))) (by nlinarith)
end Cover
/-- 证明 40 * (g + 1) ^ 3 ≤ G' g。 -/ private theorem powBoundAux_367 {a : ℕ} {G G' : ℕ → ℕ} (h : MatIsSymmCases a G G') (g : ℕ) :
    40 * (g + 1) ^ 3 ≤ G' g := by
  have hidAux : id ≤ G := fun b =>
    calc b ≤ a + b + 2 := by omega
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
      _ ≤ G b := h.1.2 b
  have h9Aux : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le hidAux 8 (G g)
  have hk : 9 ≤ (a + 10) ^ 2 := (Nat.pow_le_pow_left (show 3 ≤ a + 10 by omega) 2).trans' le_rfl
  calc 40 * (g + 1) ^ 3 ≤ 2 ^ 6 * (g + 2) ^ 3 := by gcongr <;> omega
    _ ≤ (g + 2) ^ 6 * (g + 2) ^ 3 := by gcongr; omega
    _ = (g + 2) ^ 9 := by ring
    _ ≤ (a + g + 2) ^ 9 := by gcongr; omega
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) hk
    _ ≤ G g := h.1.2 g
    _ ≤ G^[9] g := h9Aux
    _ ≤ G' g := h.2 g
/-- 证明在放宽增长界后成立的估计。 -/ theorem HeightResidueShortCoversData.baseAux_3 : IntermediateFieldSubmodMatrixData MvPolyNatDegreeCond := by
  intro a G G' hG γ σ ν ζ φ _ _ 𝒜 M g τ hg h𝒜 hτ
  obtain ⟨hD, hW, hz, hβ⟩ := natDegreeZeroLe 𝒜 M τ (by omega) h𝒜 hτ
  have hE := powBoundAux_367 hG g
  exact ⟨HasseDerivOneHasseDerivMapTheory.algMap 𝒜 M τ, ⟨boundedDegree hD hE, boundedDegree_7 hW hE,
    fun f i => boundedDegree_7 (hz f i) hE, fun f => boundedDegree_7 (hβ f) hE⟩,
    HasseDerivOneHasseDerivMapTheory.valuesDsimp 𝒜 M τ⟩
end Arithmetic.V.SubIffFam
end
end

end
