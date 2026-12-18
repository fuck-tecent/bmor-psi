import Conjectures.Goldbach.AlreadSumProduct.SharpInequalityAssembly2
import Conjectures.Goldbach.AlreadSumProduct.GermDepthBounds
import Conjectures.Goldbach.AlreadSumProduct.TangentSpaceHeights
import Conjectures.Goldbach.AlreadSumProduct.JacobianHeightDescent2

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

/-! 比较函数芽的深度与表示所需的规模。 -/

/- P.M45383 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Arithmetic.V.EffectiveForm
open Fintype (card)
namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)
/-- 规定 logAux_15 r a ^ 2 ≤ a' 等条件。 -/ def LogCardCond_6 (a a' X L r : ℕ) {ι γ β : Type} [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K)
    (y : γ → 𝒢.K) (I : Fin r → ι) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) :
    Prop :=
  logAux_15 r a ^ 2 ≤ a' ∧ 𝒢.s ≤ a ∧ 𝒢.MidMask a' X L 6 ∧ 𝒢.NormalizedUnitProximity a X L ξ ∧ 𝒢.Eval2 X L v u ∧
    card γ ≤ a ∧ (∀ k, 𝒢.CoeffEvalH X L (y k) ∧ ∃ c : ℚ, 𝒢.z.val (y k) = c) ∧
    (∀ k, ∃ c : ℚ, 𝒢.z.val (ξ (I k)) = c) ∧ (∀ i k, v i (y k) = 0) ∧ matrixDet_2 v (ξ ∘ I) ≠ 0 ∧
    LinearIndependent F (𝒢.mvPIffEval u y).row ∧ MvPolyBddDegreeCond_4 a y (ξ ∘ I) ξ
/-- 要求存在满足所列约束的 c。 -/ def DerivationAlgClosureCond (b : ℕ) {γ ι μ : Type} {r : ℕ} (y : γ → 𝒢.K) (t : Fin r → 𝒢.K) (ξ : ι → 𝒢.K)
    (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (f : μ → 𝒢.K) : Prop :=
  ∀ v' : Fin r → Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K),
    (∀ i g, v' i (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) g) = algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (v i g)) →
    ∀ (O : ValuationSubring (AlgebraicClosure 𝒢.K)) (𝒲 : ValSubringNeZeroUnitGermData O b)
      (D : Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K)),
      (∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, BddDegA b P →
        algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (MvPolynomial.aeval (Sum.elim y t) P) = 0 ∨
          algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (MvPolynomial.aeval (Sum.elim y t) P) ∈ 𝒲.H) →
      (∀ l, 𝒲.SuccH D (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (f l))) →
        ∃ c : Fin r → AlgebraicClosure 𝒢.K, ∀ l, 𝒲.SuccH (D + ∑ i, c i • v' i) (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (ξ l))
/-- 规定所列各项幂条件。 -/ def AbsValCastCond_3 (n M : ℕ) {ι μ κ β : Type} [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  ∀ (w : AbsoluteValue F ℝ) (C : β → ℚ), let a := fun l => ((Rat.cast ∘ C) ᵥ* 𝒢.mvPIffEval u f) l / 𝒢.z.val (f l)
    let b := fun (C' : κ → F) l => (C' ᵥ* 𝒢.mvPIffEval v ξ + (Rat.cast ∘ C) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l)
    (∀ d : ℕ, (∀ j : ℕ, j ≠ 0 → 1 ≤ w j * j ^ d) → (∀ l, w (a l) ≤ 1) → ∃ C', ∀ l, w (b C' l) ≤ M ^ (d + 1)) ∧
    ∀ q : ℕ, q.Prime → n < q → IsNonarchimedean w → w q < 1 → (∀ l, w (a l) ≤ 1) → ∃ C', ∀ l, w (b C' l) ≤ 1
/-- 要求存在满足所列约束的 C'。 -/ def AbsValCastCond_2 (n : ℕ) {ι μ κ β : Type} [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  ∀ (w : AbsoluteValue F ℝ) (C : β → ℚ), let a := fun l => ((Rat.cast ∘ C) ᵥ* 𝒢.mvPIffEval u f) l / 𝒢.z.val (f l)
    let b := fun (C' : κ → F) l => (C' ᵥ* 𝒢.mvPIffEval v ξ + (Rat.cast ∘ C) ᵥ* 𝒢.mvPIffEval u ξ) l / 𝒢.z.val (ξ l)
    ∀ q : ℕ, q.Prime → n < q → IsNonarchimedean w → w q < 1 →
      ∀ ρ : ℚ, w (q * ρ) ≤ 1 → (∀ l, ∃ e : ℤ, w (𝒢.z.val (f l)) = w q ^ e ∧ w (a l - ρ * e) ≤ 1) →
        ∃ C', ∀ l, w (q * b C' l) ≤ 1 ∧ ∀ e : ℤ, w (𝒢.z.val (ξ l)) = w q ^ e → w (q * (b C' l - ρ * e)) < 1
end Germ
/-- 要求存在 N 等，使所列约束同时成立。 -/ def CharZeroGermCond_17 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r : ℕ) (ι γ β : Type)
  [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.LogCardCond_6 a a' X L r ξ y I v u →
    ∃ (N : ℕ) (τ : Fin N → MvPolynomial γ ℤ), let f := fun l => MvPolynomial.aeval y (τ l)
      (∀ l, BddDegA (logAux_15 r a) (τ l)) ∧ 𝒢.NormalizedUnitProximity (2 * logAux_15 r a) X (L + dimA a' 1) f ∧
        LinearIndependent F (𝒢.mvPIffEval u f).row ∧ 𝒢.DerivationAlgClosureCond (logAux_15 r a) y (ξ ∘ I) ξ v f
/-- 规定 AbsValCastCond_3 的适用条件。 -/ def CharZeroGermCond_15 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r N : ℕ)
  (ι γ β : Type) [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (τ : Fin N → MvPolynomial γ ℤ),
  𝒢.LogCardCond_6 a a' X L r ξ y I v u → let f := fun l => MvPolynomial.aeval y (τ l)
    (∀ l, BddDegA (logAux_15 r a) (τ l)) → 𝒢.NormalizedUnitProximity (2 * logAux_15 r a) X (L + dimA a' 1) f →
    LinearIndependent F (𝒢.mvPIffEval u f).row → 𝒢.DerivationAlgClosureCond (logAux_15 r a) y (ξ ∘ I) ξ v f →
      𝒢.AbsValCastCond_3 a' (X ^ size (L + dimA a' 6)) ξ f v u
/-- 规定条件 𝒢.AbsValCastCond_2 a' ξ f v u。 -/ def CharZeroGermCond_16 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r N : ℕ)
  (ι γ β : Type) [Fintype ι] [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι)
  (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (τ : Fin N → MvPolynomial γ ℤ),
  𝒢.LogCardCond_6 a a' X L r ξ y I v u → let f := fun l => MvPolynomial.aeval y (τ l)
    (∀ l, BddDegA (logAux_15 r a) (τ l)) → 𝒢.NormalizedUnitProximity (2 * logAux_15 r a) X (L + dimA a' 1) f →
    LinearIndependent F (𝒢.mvPIffEval u f).row → 𝒢.DerivationAlgClosureCond (logAux_15 r a) y (ξ ∘ I) ξ v f →
      𝒢.AbsValCastCond_2 a' ξ f v u
/-- 规定条件 CharZeroGermCond_17。 -/ def GermCond_6 : Prop := SpaceAt.CharZeroDerivationCond_2 → CharZeroGermCond → PrimeCharPCond_4 → CharZeroGermCond_2 → CharZeroIsAlgClosedCond_21 → CharZeroGermCond_17
/-- 规定条件 CharZeroGermCond_15。 -/ def GermCond_14 : Prop := SpaceAt.CharZeroDerivationCond_2 → CharZeroValSubringCond_7 → CharZeroGermCond → PrimeCharPCond_4 → CharZeroGermCond_2 →
  CharZeroGermCond_7 → CharZeroPointCond_6 → CharZeroGermCond_15
/-- 规定条件 CharZeroGermCond_16。 -/ def GermCond_13 : Prop := SpaceAt.CharZeroDerivationCond_2 → CharZeroValSubringCond_7 → CharZeroGermCond → PrimeCharPCond_4 → CharZeroGermCond_2 →
  CharZeroPointCond_6 → CharZeroGermCond_16
/-- 规定条件 CharZeroGermCond_3。 -/ def GermCond_11 : Prop := CharZeroGermCond_17 → CharZeroGermCond_15 → CharZeroGermCond_16 → CharZeroGermCond_3
end Arithmetic.V.SharpForm
end
end

/- P.M38764 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.ValSubringAlgebraMapCond_10
open Matrix Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm
open Fintype (card)
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer)
/-- 证明 (∑ i, c i • d i) x = ∑ i, c i * d i x。 -/ theorem sumEq_122 {A : Type} [Field A] [CharZero A] {ι : Type} [Fintype ι]
    (c : ι → A)
    (d : ι → Derivation ℚ A A) (x : A) : (∑ i, c i • d i) x = ∑ i, c i * d i x := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := A) (M := A))
    (fun i => c i • d i) Finset.univ) x
  simpa only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply,
    smul_eq_mul] using h
/-- 用幂定义 neZeroUnit。 -/ def neZeroUnit {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (n : ℕ)
    (hnatImpl : ∀ j : ℕ, 0 < j → j ≤ n → O.valuation (j : Ω) = 1) : ValSubringNeZeroUnitGermData O n where
  H := {x | x ≠ 0}
  ch := fun _ => 0
  ne_zero := fun h => h rfl
  unit := fun y hy => ⟨fun h => by simp [show y = 0 from h] at hy, by simp⟩
  mul := fun y hy y' hy' => ⟨mul_ne_zero hy hy', by simp⟩
  inv := fun y hy => inv_ne_zero hy
  root := fun y j hj _ hy h => hy (by simp [h, zero_pow hj.ne'])
  integral := fun _ _ => O.zero_mem
  nat := hnatImpl
/-- 证明左端属于 O。 -/ theorem algebraMapMemO_7 {F : Type} [Field F] (𝒢 : Germ F) {b r N : ℕ} {γ ι : Type}
    {y : γ → 𝒢.K} {t : Fin r → 𝒢.K} {ξ : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K}
    {f : Fin N → 𝒢.K} (hsatAux : 𝒢.DerivationAlgClosureCond b y t ξ v f) (hξ : ∀ l, ξ l ≠ 0)
    (hlift : SpaceAt.CharZeroDerivationCond_2) (D : Derivation ℚ 𝒢.K 𝒢.K) (I' : Fin r → ι)
    (W : Fin r → ι → 𝒢.K) (hW : ∀ i l, v i (ξ l) / ξ l = ∑ k, v i (ξ (I' k)) / ξ (I' k) * W k l)
    (O : ValuationSubring (AlgebraicClosure 𝒢.K))
    (hnatImpl : ∀ j : ℕ, 0 < j → j ≤ b → O.valuation (j : AlgebraicClosure 𝒢.K) = 1)
    (hf : ∀ m, algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (D (f m) / f m) ∈ O)
    (hWO : ∀ k l, algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) (W k l) ∈ O) (l : ι) :
    algebraMap 𝒢.K (AlgebraicClosure 𝒢.K)
      (D (ξ l) / ξ l - ∑ k, D (ξ (I' k)) / ξ (I' k) * W k l) ∈ O := by
  classical
  set φ := algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) with hφ
  obtain ⟨D', hD'⟩ := hlift 𝒢.K D
  choose v' hv' using fun i => hlift 𝒢.K (v i)
  simp only [← hφ] at hD' hv'
  by_contra hg
  set g := φ (D (ξ l) / ξ l - ∑ k, D (ξ (I' k)) / ξ (I' k) * W k l) with hgdef
  have hg0 : g ≠ 0 := fun h => hg (h ▸ O.zero_mem)
  have hπ : O.valuation g⁻¹ < 1 := by
    have h1 : ¬ O.valuation g ≤ 1 := fun h => hg ((O.valuation_le_one_iff g).mp h)
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (lt_of_not_ge h1)
  have hvalAux : ∀ x : 𝒢.K, φ x ∈ O → O.valuation (g⁻¹ * φ x) < 1 := fun x hx => by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le hπ ((O.valuation_le_one_iff _).mpr hx)
  obtain ⟨c, hc⟩ := hsatAux v' (fun i x => hv' i x) O (neZeroUnit O b hnatImpl) (g⁻¹ • D')
    (fun P _ => eq_or_ne _ _) (fun m => by
      by_cases h0 : f m = 0
      · left; simp [h0]
      · right
        refine ⟨(map_ne_zero φ).mpr h0, ?_⟩
        have e : (g⁻¹ • D') (φ (f m)) / φ (f m) - (neZeroUnit O b hnatImpl).ch (φ (f m)) =
            g⁻¹ * φ (D (f m) / f m) := by
          simp [neZeroUnit, hD', map_div₀, mul_div_assoc]
        rw [e]
        exact hvalAux _ (hf m))
  set e : ι → AlgebraicClosure 𝒢.K := fun l' =>
    g⁻¹ * φ (D (ξ l') / ξ l') + ∑ i, c i * φ (v i (ξ l') / ξ l') with hedef
  have he : ∀ l', O.valuation (e l') < 1 := fun l' => by
    rcases hc l' with h | ⟨_, h⟩
    · exact absurd ((map_eq_zero φ).mp h) (hξ l')
    · convert h using 2
      simp only [hedef, neZeroUnit, sub_zero, ← hφ, Derivation.add_apply, Derivation.smul_apply,
        sumEq_122, smul_eq_mul, hD', hv', map_div₀, add_div,
        Finset.sum_div, mul_div_assoc]
  have key : g⁻¹ * g = e l - ∑ k, e (I' k) * φ (W k l) := by
    have hKerEqBy : ∀ i, φ (v i (ξ l) / ξ l) = ∑ k, φ (v i (ξ (I' k)) / ξ (I' k)) * φ (W k l) :=
      fun i => by rw [hW i l]; simp [map_sum, map_mul]
    simp only [hgdef, hedef, map_sub, map_sum, map_mul, hKerEqBy, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_sub]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k i => c i * φ (v i (ξ (I' k)) / ξ (I' k)) * φ (W k l))]
    simp only [mul_assoc]
    ring
  have h1 : O.valuation (g⁻¹ * g) < 1 := by
    rw [key]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (he l) ?_)
    refine Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le (he _) ((O.valuation_le_one_iff _).mpr (hWO k l))
  rw [inv_mul_cancel₀ hg0, map_one] at h1
  exact lt_irrefl _ h1
/-- 证明整性。 -/ theorem isIntegralAdjoin_35 {K : Type} [Field K] [CharZero K] {μ : Type}
    (y : μ → K) (h : K)
    (H : ∀ O : ValuationSubring (AlgebraicClosure K), (∀ q : ℚ, (q : AlgebraicClosure K) ∈ O) →
      (∀ m, algebraMap K (AlgebraicClosure K) (y m) ∈ O) →
        algebraMap K (AlgebraicClosure K) h ∈ O) :
    IsIntegral (Algebra.adjoin ℚ (Set.range y)) h := by
  set R := Algebra.adjoin ℚ (Set.range y)
  let φ : K →ₐ[ℚ] AlgebraicClosure K := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  have hφ : Function.Injective φ := φ.toRingHom.injective
  let s : Set (AlgebraicClosure K) :=
    Set.range (fun m => algebraMap K (AlgebraicClosure K) (y m)) ∪
      Set.range (fun q : ℚ => (q : AlgebraicClosure K))
  have h1 : algebraMap K (AlgebraicClosure K) h ∈
      (integralClosure (Subring.closure s) (AlgebraicClosure K)).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    intro V
    apply H V.1
    · intro q; exact V.2 (Or.inr ⟨q, rfl⟩)
    · intro m; exact V.2 (Or.inl ⟨m, rfl⟩)
  have h2 : IsIntegral (Subring.closure s) (algebraMap K (AlgebraicClosure K) h) := h1
  have hle : Subring.closure s ≤ (R.map φ).toSubring := by
    rw [Subring.closure_le]
    rintro x (⟨m, rfl⟩ | ⟨q, rfl⟩)
    · exact ⟨y m, Algebra.subset_adjoin ⟨m, rfl⟩, rfl⟩
    · have := (R.map φ).algebraMap_mem q
      simpa using this
  let e := Subalgebra.equivMapOfInjective R φ hφ
  let g : Subring.closure s →+* R :=
    { toFun := fun x => e.symm ⟨x.1, hle x.2⟩
      map_one' := by
        rw [← map_one e.symm]; rfl
      map_mul' := fun x x' => by
        rw [← map_mul e.symm]; rfl
      map_zero' := by
        rw [← map_zero e.symm]; rfl
      map_add' := fun x x' => by
        rw [← map_add e.symm]; rfl }
  have hg : ∀ x : Subring.closure s, φ (g x : K) = x := by
    intro x
    calc φ (g x : K) = ((e (g x) : R.map φ) : AlgebraicClosure K) := rfl
      _ = x := congrArg Subtype.val (e.apply_symm_apply ⟨x.1, hle x.2⟩)
  obtain ⟨p, hp, he⟩ := h2
  refine ⟨p.map g, hp.map g, ?_⟩
  apply hφ
  rw [map_zero, Polynomial.eval₂_map]
  have key : (φ : K →+* AlgebraicClosure K).comp ((algebraMap R K).comp g) =
      algebraMap (Subring.closure s) (AlgebraicClosure K) := by
    ext x; exact hg x
  have := Polynomial.hom_eval₂ p ((algebraMap R K).comp g) (φ : K →+* AlgebraicClosure K) h
  rw [key] at this
  rw [show φ (Polynomial.eval₂ ((algebraMap R K).comp g) h p) =
    (φ : K →+* AlgebraicClosure K) (Polynomial.eval₂ ((algebraMap R K).comp g) h p) from rfl, this]
  exact he
/-- 证明含矩阵的等式。 -/ theorem matrixEq_659 {F β ι μ κ : Type} [Field F] [Fintype β] [DecidableEq β] [Fintype κ]
    [DecidableEq κ] (singleAux_6 : μ → F) (hMap_315 : ι → F) (Vf : Matrix β μ F) (matrixAux_978 : Matrix β ι F)
    (arRoth : Matrix κ ι F) (If : β → μ) (hMap_311 : κ → ι) (hu : (matrixAux_80 singleAux_6 Vf If).det ≠ 0) (C : β → F)
    (l : ι) :
    ((-((fun k => (C ᵥ* matrixAux_978) (hMap_311 k) / hMap_315 (hMap_311 k)) ᵥ* (matrixAux_80 hMap_315 arRoth hMap_311)⁻¹)) ᵥ* arRoth + C ᵥ* matrixAux_978) l /
        hMap_315 l =
      ∑ a, (C ᵥ* Vf) (If a) / singleAux_6 (If a) * (((matrixAux_80 singleAux_6 Vf If)⁻¹ * matrixAux_978) a l / hMap_315 l -
        ∑ k, ((matrixAux_80 singleAux_6 Vf If)⁻¹ * matrixAux_978) a (hMap_311 k) / hMap_315 (hMap_311 k) *
          (((matrixAux_80 hMap_315 arRoth hMap_311)⁻¹ * arRoth) k l / hMap_315 l)) := by
  set sm69 := matrixAux_80 singleAux_6 Vf If
  set SgSm := matrixAux_80 hMap_315 arRoth hMap_311
  set c : β → F := fun a => (C ᵥ* Vf) (If a) / singleAux_6 (If a) with hCEqAdd
  have hc : C ᵥ* sm69 = c := by
    ext a
    simp only [sm69, c, matrixAux_80, Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.sum_div,
      mul_div_assoc]
  have hC : C = c ᵥ* sm69⁻¹ := by
    rw [← hc, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu),
      Matrix.vecMul_one]
  have hSubmodEq_96 : C ᵥ* matrixAux_978 = c ᵥ* (sm69⁻¹ * matrixAux_978) := by rw [← Matrix.vecMul_vecMul, ← hC]
  change _ = ∑ a, c a * _
  rw [Matrix.neg_vecMul, Matrix.vecMul_vecMul, hSubmodEq_96]
  simp only [Pi.add_apply, Pi.neg_apply, Matrix.vecMul, dotProduct]
  rw [neg_add_eq_sub, sub_div, Finset.sum_div, Finset.sum_div]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_div, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by ring
/-- 证明 g / x ∈ z.A 等条件。 -/ theorem mvPolyEq_17 {K F : Type} [Field K] [Field F] (z : PtA K F)
    (hz : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) {g x : K} (hg : g ∈ z.A) (hx : x ∈ z.A)
    (hx0 : z.val x ≠ 0) : g / x ∈ z.A ∧ z.val (g / x) = z.val g / z.val x := by
  have hxi : x⁻¹ ∈ z.A := hz x hx hx0
  have hx' : x ≠ 0 := fun h => hx0 (by rw [h]; exact valEqZero2 z)
  have hinv : z.val x⁻¹ = (z.val x)⁻¹ := by
    have h1 := algMap2 z hx hxi
    rw [mul_inv_cancel₀ hx', valEqOne] at h1
    exact (inv_eq_of_mul_eq_one_right h1.symm).symm
  rw [div_eq_mul_inv]
  exact ⟨z.A.mul_mem hg hxi, by rw [algMap2 z hg hxi, hinv, div_eq_mul_inv]⟩
/-- 证明 matrixDet_2 v (x ∘ I) 非零。 -/ theorem valueNeZero_276 {F : Type} [Field F] (𝒢 : Germ F) {κ ι : Type} [Fintype κ]
    [DecidableEq κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (x : ι → 𝒢.K) (I : κ → ι)
    (hx : ∀ l, x l ∈ 𝒢.z.A ∧ 𝒢.z.val (x l) ≠ 0) (hvx : ∀ a l, v a (x l) ∈ 𝒢.z.A)
    (h : (matrixAux_80 (𝒢.z.val ∘ x) (𝒢.mvPIffEval v x) I).det ≠ 0) : matrixDet_2 v (x ∘ I) ≠ 0 := by
  intro h0
  have hd := detEqMatrix 𝒢.z (Matrix.of fun a i => v a ((x ∘ I) i) / (x ∘ I) i)
    (fun a i => (mvPolyEq_17 𝒢.z 𝒢.isLocal (hvx a (I i)) (hx (I i)).1 (hx (I i)).2).1)
  have hm : (Matrix.of fun a i => v a ((x ∘ I) i) / (x ∘ I) i).map 𝒢.z.val =
      matrixAux_80 (𝒢.z.val ∘ x) (𝒢.mvPIffEval v x) I := by
    ext a i
    simp only [Matrix.map_apply, Matrix.of_apply, Function.comp_apply, matrixAux_80, Germ.mvPIffEval]
    exact (mvPolyEq_17 𝒢.z 𝒢.isLocal (hvx a (I i)) (hx (I i)).1 (hx (I i)).2).2
  apply h
  rw [← hm, ← hd.2]
  unfold matrixDet_2 at h0
  rw [h0, valEqZero2]
/-- 证明向量族的线性无关性。 -/ theorem linearIndependentGtRow {F : Type} [Field F] [CharZero F] (𝒢 : Germ F)
    (hgateAux : PrimeCharPCond_4) {a X L r : ℕ} (pNat_3 : 𝒢.MidMask a X L 2) {ι : Type} [Fintype ι]
    (hι : card ι ≤ a) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (ξ : ι → 𝒢.K) (I : Fin r → ι)
    (hreg : ∀ i l, 𝒢.CoeffEvalH X L (v i (ξ l))) (hjacImpl : matrixDet_2 v (ξ ∘ I) ≠ 0) :
    LinearIndependent F (𝒢.mvPIffEval v ξ).row := by
  classical
  set M : Matrix (Fin r) ι 𝒢.K := Matrix.of fun i l => v i (ξ l) with hM
  have hLinearIndependentEqBy_7 : LinearIndependent 𝒢.K M.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hvAux : g ᵥ* (Matrix.of fun a i => v a ((ξ ∘ I) i) / (ξ ∘ I) i) = 0 := by
      ext j
      have := congrFun hg (I j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row, hM, Matrix.of_apply,
        Pi.zero_apply] at this
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply,
        ← mul_div_assoc, ← Finset.sum_div, this, zero_div]
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hjacImpl hvAux)
  have h1 := (hgateAux F 𝒢 a X L pNat_3).1 (Fin r) ι M hι fun i j => hreg i j
  have h2 : M.map 𝒢.z.val = 𝒢.mvPIffEval v ξ := by ext i l; rfl
  rw [h2, hLinearIndependentEqBy_7.rank_matrix, Matrix.rank_eq_finrank_span_row] at h1
  exact linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Set.finrank]; exact h1.symm)
/-- 证明 a * a ≤ logAux_15 r a。 -/ theorem mulLeLog_14 (r a : ℕ) : a * a ≤ logAux_15 r a := by
  have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have h2 : 2 * (Nat.log 2 a + 1) ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) :=
    Nat.mul_le_mul ((by norm_num : 2 ≤ 32).trans (Nat.le_self_pow (by omega) 32)) (by omega)
  calc a * a ≤ 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 a + 1) := Nat.mul_le_mul h1.le h1.le
    _ = 2 ^ (2 * (Nat.log 2 a + 1)) := by rw [← pow_add]; ring_nf
    _ ≤ logAux_15 r a := Nat.pow_le_pow_right (by norm_num) h2
/-- 证明 4 ≤ logAux_15 r a。 -/ theorem logBound_537 (r a : ℕ) : 4 ≤ logAux_15 r a := by
  have h2 : 2 ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) :=
    (by omega : 2 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ logAux_15 r a     := Nat.pow_le_pow_right (by norm_num) h2
/-- 证明 a ≤ logAux_15 r a。 -/ theorem aBound (r a : ℕ) : a ≤ logAux_15 r a := by
  have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have h2 : Nat.log 2 a + 1 ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) := by
    have : 1 ≤ 32 ^ (r + 2) := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  exact h1.le.trans (Nat.pow_le_pow_right (by norm_num) h2)
/-- 证明 logAux_15 r a ≤ a'。 -/ theorem logBound_328 {r a a' : ℕ} (ha' : logAux_15 r a ^ 2 ≤ a') :
    logAux_15 r a ≤ a' := by
  have := logBound_537 r a
  nlinarith
/-- 证明 1 ≤ a'。 -/ theorem oneBound_136 {r a a' : ℕ} (ha' : logAux_15 r a ^ 2 ≤ a') : 1 ≤ a' := by
  have := logBound_537 r a
  have := logBound_328 ha'
  omega
/-- 证明 N + r * n ≤ a'。 -/ theorem addBound_395 {a a' r N n : ℕ} (hN : N ≤ 2 * logAux_15 r a)
    (hn : n ≤ a) (hr : r ≤ a) (ha' : logAux_15 r a ^ 2 ≤ a') : N + r * n ≤ a' := by
  have h1 := mulLeLog_14 r a
  have h2 := logBound_537 r a
  have h3 : r * n ≤ a * a := Nat.mul_le_mul hr hn
  have h4 : 3 * logAux_15 r a ≤ logAux_15 r a ^ 2 := by nlinarith
  omega
/-- 以 L + dimA a' 6 作为左端的上界。 -/ theorem dimBound_19 (a' L r : ℕ) (hr : r ≤ a') :
    L + dimA a' 1 + dimA a' 3 + dimA a' 2 + (r + 6) * dimA a' 1 + dimA a' 4 + 1 ≤
      L + dimA a' 6 := by
  simp only [dimA, pow_one]
  set c := 1000 * (a' + 1) with hc
  have hc1 : 1000 ≤ c := by omega
  have hrc : r + 6 ≤ c := by omega
  have hc0 : 0 < c := by omega
  have e1 : c ≤ c ^ 5 := by
    calc c = c ^ 1 := (pow_one c).symm
      _ ≤ c ^ 5 := Nat.pow_le_pow_right hc0 (by norm_num)
  have e2 : c ^ 2 ≤ c ^ 5 := Nat.pow_le_pow_right hc0 (by norm_num)
  have e3A : c ^ 3 ≤ c ^ 5 := Nat.pow_le_pow_right hc0 (by norm_num)
  have e4 : c ^ 4 ≤ c ^ 5 := Nat.pow_le_pow_right hc0 (by norm_num)
  have e0 : 1 ≤ c ^ 5 := Nat.one_le_pow _ _ hc0
  have erA : (r + 6) * c ≤ c ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right c hrc
  have e6 : 6 * c ^ 5 ≤ c ^ 6 := by
    rw [pow_succ, mul_comm 6]
    exact Nat.mul_le_mul_left _ (by omega)
  omega
/-- 证明 2 * size L ≤ size (L + 1)。 -/ theorem sizeBound_14 (L : ℕ) : 2 * size L ≤ size (L + 1) := by
  have h := sizeBound_4P2377 L
  have e : size (L + 1) = size L * size L := by
    unfold size
    rw [pow_succ, pow_mul, sq]
  rw [e]
  exact Nat.mul_le_mul_right _ h
/-- 证明 n ≤ X ^ size L。 -/ theorem nLeSize {n X L : ℕ} (hX : 2 ≤ X) (h : n ≤ L) : n ≤ X ^ size L :=
  calc n ≤ L := h
    _ ≤ size L := szBd3 L
    _ ≤ 2 ^ size L := Nat.lt_two_pow_self.le
    _ ≤ X ^ size L := Nat.pow_le_pow_left hX _
/-- 给出 v i (ξ l) / ξ l 的等价表达式。 -/ theorem sumEq_283 {K : Type} [Field K] [CharZero K] {r : ℕ} {ι : Type}
    (v : Fin r → Derivation ℚ K K) (P : Matrix (Fin r) (Fin r) K) (ξ : ι → K) (I : Fin r → ι)
    (hξ : ∀ l, ξ l ≠ 0)
    (hSpanGtWithLp : ∀ i k, (∑ b, P i b • v b) (ξ (I k)) = if i = k then ξ (I k) else 0) (i : Fin r)
    (l : ι) :
    v i (ξ l) / ξ l = ∑ k, v i (ξ (I k)) / ξ (I k) * ((∑ b, P k b • v b) (ξ l) / ξ l) := by
  set G : Matrix (Fin r) (Fin r) K := Matrix.of fun i k => v i (ξ (I k)) / ξ (I k) with hG
  have hPG : P * G = 1 := by
    ext i k
    have h := hSpanGtWithLp i k
    rw [sumEq_122] at h
    simp only [Matrix.mul_apply, hG, Matrix.of_apply, Matrix.one_apply, ← mul_div_assoc,
      ← Finset.sum_div, h]
    split_ifs <;> simp [hξ]
  have err16 : G * P = 1 := mul_eq_one_comm.mp hPG
  have e : ∀ b, ∑ k, G i k * P k b = if i = b then 1 else 0 := fun b => by
    have h := congrFun (congrFun err16 i) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  calc v i (ξ l) / ξ l = ∑ b, (∑ k, G i k * P k b) * (v b (ξ l) / ξ l) := by
        simp [e]
    _ = ∑ k, ∑ b, G i k * P k b * (v b (ξ l) / ξ l) := by
        rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ = ∑ k, v i (ξ (I k)) / ξ (I k) * ((∑ b, P k b • v b) (ξ l) / ξ l) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sumEq_122, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [hG, Matrix.of_apply]
        ring
/-- 归纳得 w (∑ i ∈ s, x i) ≤ 1。 -/ theorem sumLeOne_3 {F : Type} [Field F] {κ : Type}
    (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) (s : Finset κ) (x : κ → F)
    (hx : ∀ i ∈ s, w (x i) ≤ 1) : w (∑ i ∈ s, x i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hw _ _).trans (max_le (hx i (Finset.mem_insert_self i s))
      (ih fun j hj => hx j (Finset.mem_insert_of_mem hj)))
/-- 归纳得有限和满足 CoeffEvalH 条件。 -/ theorem cardMembership_4 {F : Type} [Field F] (𝒢 : Germ F) {a X : ℕ}
    (aevalEqEvalEval : ∀ L : ℕ, ∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a →
      a ≤ L → 2 ≤ X → card ι ≤ 2 ^ a → (∀ l, 𝒢.CoeffEvalH X L (y l)) → MatDer X (size L) P →
        𝒢.CoeffEvalH X (L + dimA a 1) (MvPolynomial.aeval y P))
    (hs : 𝒢.s ≤ a) (ha : 0 < a) (hX : 2 ≤ X) {κ : Type} (g : κ → 𝒢.K) (t : Finset κ) :
    ∀ L : ℕ, a ≤ L → (∀ k ∈ t, 𝒢.CoeffEvalH X L (g k)) →
      𝒢.CoeffEvalH X (L + (t.card + 1) * dimA a 1) (∑ k ∈ t, g k) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro L hALeL _
    have h := aevalEqEvalEval L (Fin 0) Fin.elim0 (MvPolynomial.C 0) hs hALeL hX (by simp)
      (fun l => l.elim0) (mvPolyAux_249 (sizePos L) 0 (by simp))
    simpa using h
  | insert i t hi ih =>
    intro L hALeL hg
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have h1 := ih L hALeL fun k hk => hg k (Finset.mem_insert_of_mem hk)
    have h2 : 𝒢.CoeffEvalH X (L + (t.card + 1) * dimA a 1) (g i) :=
      𝒢.sizedAux_2 (by omega) le_rfl (by omega) (hg i (Finset.mem_insert_self i t))
    have h3 := dimAux_7 𝒢 (aevalEqEvalEval _) hs ha (by omega) hX h2 h1
    rw [show L + (t.card + 1 + 1) * dimA a 1 = L + (t.card + 1) * dimA a 1 + dimA a 1 by ring]
    exact h3
end Arithmetic.V.SharpForm.ValSubringAlgebraMapCond_10
end
end

/- P.M03616 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm.ValSubringAlgebraMapCond_10
open Fintype (card)
/-- 证明条件 GermCond_14。 -/ theorem hfindHbasis : GermCond_14 := by
  intro extAux_5 uniformPoints_4 updateAux_19 hgateAux finrankAux_22 hIB hPW F _ _ 𝒢 a a' X L r N ι γ β _ _ _ ξ y I v u τ hsetAux f hτ
    hfU hfind hsatAux w C A B
  classical
  obtain ⟨hb2, hsa, pNat_3, hTopologicalSpaceEq, hbasis, -, -, -, -, hjacImpl, -, -⟩ := hsetAux
  have hHbasis : 𝒢.s ≤ a' := pNat_3.1
  have hHbasis_2 : a' ≤ L := pNat_3.2.1
  have hX : 2 ≤ X := pNat_3.2.2.1
  have hX1 : 1 ≤ X := by omega
  have hSubtypeDistinct : 0 < a' := oneBound_136 hb2
  have hLogEqLogBound_5 : logAux_15 r a ≤ a' := logBound_328 hb2
  have hALeB : a ≤ logAux_15 r a := aBound r a
  have hcard := hbasis.2
  simp only [Fintype.card_fin] at hcard
  have isAlgAux_152 : r ≤ a' := by omega
  have hCardEq_127 : card β ≤ a' := by omega
  have hAlgebraMapEq_97 : card ι ≤ a' := by have := hTopologicalSpaceEq.1; omega
  have hFAux_2 : 𝒢.LeadInlCarrier X L v :=
    ⟨hbasis.1.1.comp Sum.inl Sum.inl_injective, fun b i => hbasis.1.2 (Sum.inl b) i⟩
  have huF : 𝒢.LeadInlCarrier X L u :=
    ⟨hbasis.1.1.comp Sum.inr Sum.inr_injective, fun b i => hbasis.1.2 (Sum.inr b) i⟩
  have hSumMemPowerset := dimBound_19 a' L r isAlgAux_152
  obtain ⟨c1, hc1⟩ : ∃ c, c = dimA a' 1 := ⟨_, rfl⟩
  obtain ⟨c2, hc2Aux⟩ : ∃ c, c = dimA a' 2 := ⟨_, rfl⟩
  obtain ⟨c3A, hc3⟩ : ∃ c, c = dimA a' 3 := ⟨_, rfl⟩
  obtain ⟨ofNatH, hc4Impl⟩ : ∃ c, c = dimA a' 4 := ⟨_, rfl⟩
  obtain ⟨dvdRflAlg, hc6Impl⟩ : ∃ c, c = dimA a' 6 := ⟨_, rfl⟩
  obtain ⟨R1A, hR1⟩ : ∃ R, R = (r + 1) * dimA a' 1 := ⟨_, rfl⟩
  have hDimEqAdd : (r + 6) * dimA a' 1 = R1A + 5 * c1 := by rw [hR1, hc1]; ring
  rw [hDimEqAdd] at hSumMemPowerset
  have h21 : c1 ≤ c2 := by rw [hc1, hc2Aux]; exact dimBound_2 a' (by norm_num)
  have h32 : c2 ≤ c3A := by rw [hc2Aux, hc3]; exact dimBound_2 a' (by norm_num)
  have idealAux_69 : c3A ≤ ofNatH := by rw [hc3, hc4Impl]; exact dimBound_2 a' (by norm_num)
  have hValEq_50 : 1 ≤ c1 := by rw [hc1]; exact dimPos a' 1
  rw [← hc1, ← hc2Aux, ← hc3, ← hc4Impl, ← hc6Impl] at hSumMemPowerset
  obtain ⟨hLNonneg, hL0Aux⟩ : ∃ L', L' = L + c1 + c3A := ⟨_, rfl⟩
  obtain ⟨L1, hL1Aux⟩ : ∃ L', L' = hLNonneg + c2 := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L', L' = L1 + c1 := ⟨_, rfl⟩
  obtain ⟨SubmoduleFinrankCondition, hL3⟩ : ∃ L', L' = L2 + c1 := ⟨_, rfl⟩
  obtain ⟨ConstantCoeffRingHomCond, hunitAux_8⟩ : ∃ L', L' = L + c1 + c3A + c2 + (R1A + 5 * c1) := ⟨_, rfl⟩
  have hInsertNotMem : ∀ L' k, L ≤ L' → L' + dimA a' k ≤ L + dvdRflAlg → 𝒢.MidMask a' X L' k := fun L' k h1 h2 =>
    ⟨hHbasis, hHbasis_2.trans h1, hX, fun H hH hs => pNat_3.2.2.2 H hH
      (sizeAux_2 hX1 le_rfl (sizeBound_2 (hc6Impl ▸ h2)) hs)⟩
  have primesCond_5 : ∀ {L' L'' : ℕ} {g : 𝒢.K}, L' ≤ L'' → 𝒢.CoeffEvalH X L' g → 𝒢.CoeffEvalH X L'' g :=
    fun h hg => 𝒢.sizedAux_2 hX1 le_rfl h hg
  have hD : ∀ (L' : ℕ) (d : Derivation ℚ 𝒢.K 𝒢.K) (g : 𝒢.K), L ≤ L' → L' + c2 ≤ L + dvdRflAlg →
      𝒢.CoeffEvalH X L' g → (∀ i, 𝒢.CoeffEvalH X L' (d (𝒢.T i))) → 𝒢.CoeffEvalH X (L' + c2) (d g) :=
    fun L' d g h1 h2 hg hd =>
      hc2Aux ▸ (updateAux_19 F 𝒢 a' X L').2.2.2.2.2.1 g d (hInsertNotMem L' 2 h1 (hc2Aux ▸ h2)) hg hd
  have hInv : ∀ (L' : ℕ) (g : 𝒢.K), L ≤ L' → L' + 1 ≤ L + dvdRflAlg → 𝒢.CoeffEvalH X L' g →
      𝒢.CoeffEvalH X (L' + 1) g⁻¹ :=
    fun L' g h1 h2 hg => ((updateAux_19 F 𝒢 a' X L').2.2.2.2.1 g (hInsertNotMem L' 0 h1 (by simpa [dimA] using h2))
      hg).2
  have hMul : ∀ (L' : ℕ) {g g' : 𝒢.K}, a' ≤ L' → 𝒢.CoeffEvalH X L' g → 𝒢.CoeffEvalH X L' g' →
      𝒢.CoeffEvalH X (L' + c1) (g * g') :=
    fun L' _ _ h hg hg' => hc1 ▸ polynomialEq_5 𝒢 (updateAux_19 F 𝒢 a' X L').2.2.2.1 hHbasis hSubtypeDistinct h hX hg hg'
  have hSub : ∀ (L' : ℕ) {g g' : 𝒢.K}, a' ≤ L' → 𝒢.CoeffEvalH X L' g → 𝒢.CoeffEvalH X L' g' →
      𝒢.CoeffEvalH X (L' + c1) (g - g') :=
    fun L' _ _ h hg hg' => hc1 ▸ dimAux_12 𝒢 (updateAux_19 F 𝒢 a' X L').2.2.2.1 hHbasis hSubtypeDistinct h hX hg hg'
  have hfA : ∀ m, f m ∈ 𝒢.z.A ∧ 𝒢.z.val (f m) ≠ 0 := fun m => ⟨(hfU.2 m).1.1, (hfU.2 m).2⟩
  have hAMembership_2 : ∀ l, ξ l ∈ 𝒢.z.A ∧ 𝒢.z.val (ξ l) ≠ 0 := fun l => ⟨(hTopologicalSpaceEq.2 l).1.1, (hTopologicalSpaceEq.2 l).2⟩
  have hValueNeZero_17 : ∀ l, ξ l ≠ 0 := fun l h => (hAMembership_2 l).2 (by rw [h]; exact valEqZero2 _)
  have hfR : ∀ m, 𝒢.CoeffEvalH X hLNonneg (f m) := fun m => primesCond_5 (by omega) ((hfU.2 m).1)
  have rationalPoint_11 : ∀ l, 𝒢.CoeffEvalH X hLNonneg (ξ l) := fun l => primesCond_5 (by omega) (hTopologicalSpaceEq.2 l).1
  have hIsLocal_3 : ∀ b m, 𝒢.CoeffEvalH X L1 (u b (f m)) := fun b m =>
    hL1Aux ▸ hD hLNonneg _ _ (by omega) (by omega) (hfR m) fun i => primesCond_5 (by omega) (huF.2 b i)
  have hIsLocal_2 : ∀ i l, 𝒢.CoeffEvalH X L1 (v i (ξ l)) := fun i l =>
    hL1Aux ▸ hD hLNonneg _ _ (by omega) (by omega) (rationalPoint_11 l) fun k => primesCond_5 (by omega) (hFAux_2.2 i k)
  obtain ⟨If, hIf, hUniformPoints_4⟩ := uniformPoints_4 F (Fin N) β w (𝒢.z.val ∘ f) (𝒢.mvPIffEval u f) (fun m => (hfA m).2)
    hfind
  have hIsLocal_5 := linearIndependentGtRow 𝒢 hgateAux (hInsertNotMem L1 2 (by omega) (by rw [← hc2Aux]; omega))
    hAlgebraMapEq_97 v ξ I hIsLocal_2 hjacImpl
  obtain ⟨hMap_311, hUpdateOfNe, hUniformPoints_6⟩ := uniformPoints_4 F ι (Fin r) w (𝒢.z.val ∘ ξ) (𝒢.mvPIffEval v ξ) (fun l => (hAMembership_2 l).2)
    hIsLocal_5
  have castGt_2 := valueNeZero_276 𝒢 u f If hfA (fun b m => (hIsLocal_3 b m).1) hIf
  have hSpecMapEq := valueNeZero_276 𝒢 v ξ hMap_311 hAMembership_2 (fun i l => (hIsLocal_2 i l).1) hUpdateOfNe
  obtain ⟨ComapEqIsGaloisCond, hAsIdealIff⟩ := finrankAux_22 F 𝒢 a' X (L + dimA a' 1) β (f ∘ If) u
    (hInsertNotMem _ 3 (by omega) (by rw [← hc1, ← hc3]; omega)) ⟨hCardEq_127, fun b => hfU.2 (If b)⟩
    (𝒢.sizedAux_5 hX1 le_rfl (by omega) huF) castGt_2
  obtain ⟨hIsLocal_11, hIsLocal_10, -, hSubmodMatrixEqBy_6, -, -⟩ := hAsIdealIff
  obtain ⟨elim6, hPv⟩ := finrankAux_22 F 𝒢 a' X L (Fin r) (ξ ∘ hMap_311) v (hInsertNotMem L 3 le_rfl (by rw [← hc3]; omega))
    ⟨by simpa using isAlgAux_152, fun k => hTopologicalSpaceEq.2 (hMap_311 k)⟩ hFAux_2 hSpecMapEq
  obtain ⟨hIsLocal_9, hIsLocal_7, -, hIsLocal_6, hIsLocal_8, -⟩ := hPv
  rw [← hc1, ← hc3] at hIsLocal_11 hSubmodMatrixEqBy_6
  rw [← hc3] at hIsLocal_9 hIsLocal_6
  set sm69 := matrixAux_80 (𝒢.z.val ∘ f) (𝒢.mvPIffEval u f) If with boundedDegree_139
  set SgSm := matrixAux_80 (𝒢.z.val ∘ ξ) (𝒢.mvPIffEval v ξ) hMap_311 with hZAux
  have hSubmodEq_134 : ComapEqIsGaloisCond.map 𝒢.z.val = sm69⁻¹ := hIsLocal_10
  have hElimEq_44 : elim6.map 𝒢.z.val = SgSm⁻¹ := hIsLocal_7
  set u' : β → Derivation ℚ 𝒢.K 𝒢.K := fun b => ∑ b', ComapEqIsGaloisCond b b' • u b' with hu'
  set matrixEq_263 : Fin r → Derivation ℚ 𝒢.K 𝒢.K := fun k => ∑ i, elim6 k i • v i with hSmId5
  set W : Fin r → ι → 𝒢.K := fun k l => matrixEq_263 k (ξ l) / ξ l with hWdef
  set h : β → ι → 𝒢.K := fun b l =>
    u' b (ξ l) / ξ l - ∑ k, u' b (ξ (hMap_311 k)) / ξ (hMap_311 k) * W k l with isLocalAux
  have hW : ∀ i l, v i (ξ l) / ξ l = ∑ k, v i (ξ (hMap_311 k)) / ξ (hMap_311 k) * W k l :=
    fun i l => sumEq_283 v elim6 ξ hMap_311 hValueNeZero_17 hIsLocal_8 i l
  have hIsLocal : ∀ b m, 𝒢.CoeffEvalH X L1 (u' b (f m)) := fun b m =>
    hL1Aux ▸ hD hLNonneg _ _ (by omega) (by omega) (hfR m) fun i => hL0Aux ▸ hSubmodMatrixEqBy_6.2 b i
  have hIsLocal_4 : ∀ b l, 𝒢.CoeffEvalH X L1 (u' b (ξ l)) := fun b l =>
    hL1Aux ▸ hD hLNonneg _ _ (by omega) (by omega) (rationalPoint_11 l) fun i => hL0Aux ▸ hSubmodMatrixEqBy_6.2 b i
  have hMatrixEqEq_10 : ∀ k l, 𝒢.CoeffEvalH X L1 (matrixEq_263 k (ξ l)) := fun k l =>
    hL1Aux ▸ hD hLNonneg _ _ (by omega) (by omega) (rationalPoint_11 l) fun i => primesCond_5 (by omega) (hIsLocal_6.2 k i)
  have hfI : ∀ m, 𝒢.CoeffEvalH X L1 (f m)⁻¹ := fun m =>
    primesCond_5 (by omega) (hInv hLNonneg _ (by omega) (by omega) (hfR m))
  have hMulNeMulNeZero_3 : ∀ l, 𝒢.CoeffEvalH X L1 (ξ l)⁻¹ := fun l =>
    primesCond_5 (by omega) (hInv hLNonneg _ (by omega) (by omega) (rationalPoint_11 l))
  have hMulBound_24 : ∀ b m, 𝒢.CoeffEvalH X L2 (u' b (f m) / f m) := fun b m => by
    rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (hIsLocal b m) (hfI m)
  have hMulLeM : ∀ b l, 𝒢.CoeffEvalH X L2 (u' b (ξ l) / ξ l) := fun b l => by
    rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (hIsLocal_4 b l) (hMulNeMulNeZero_3 l)
  have extAux_6 : ∀ k l, 𝒢.CoeffEvalH X L2 (W k l) := fun k l => by
    simp only [hWdef]; rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (hMatrixEqEq_10 k l) (hMulNeMulNeZero_3 l)
  have hHMemR : ∀ b l, 𝒢.CoeffEvalH X ConstantCoeffRingHomCond (h b l) := fun b l => by
    have h1 : ∀ k, 𝒢.CoeffEvalH X SubmoduleFinrankCondition (u' b (ξ (hMap_311 k)) / ξ (hMap_311 k) * W k l) := fun k => by
      rw [hL3]; exact hMul L2 (by omega) (hMulLeM b (hMap_311 k)) (extAux_6 k l)
    have h2 := cardMembership_4 𝒢 (fun L' => (updateAux_19 F 𝒢 a' X L').2.2.2.1) hHbasis hSubtypeDistinct hX
      (fun k => u' b (ξ (hMap_311 k)) / ξ (hMap_311 k) * W k l) Finset.univ SubmoduleFinrankCondition (by omega)
      fun k _ => h1 k
    rw [Finset.card_univ, Fintype.card_fin, ← hR1] at h2
    have h3 := hSub (SubmoduleFinrankCondition + R1A) (by omega) (primesCond_5 (by omega) (hMulLeM b l)) h2
    exact primesCond_5 (by omega) h3
  have hHbasis_7 : ∀ b m, u b (f m) ∈ 𝒢.z.A := fun b m => (hIsLocal_3 b m).1
  have hHbasis_4 : ∀ b l, u b (ξ l) ∈ 𝒢.z.A := fun b l =>
    (hL1Aux ▸ hD hLNonneg _ _ (by omega) (by omega) (rationalPoint_11 l) fun i => primesCond_5 (by omega) (huF.2 b i)).1
  have hHbasis_6 : ∀ i l, v i (ξ l) ∈ 𝒢.z.A := fun i l => (hIsLocal_2 i l).1
  have hrf : 𝒢.mvPIffEval u' f = sm69⁻¹ * 𝒢.mvPIffEval u f := by
    rw [← hSubmodEq_134]; exact 𝒢.sumEqMul_12 ComapEqIsGaloisCond u f (fun b b' => (hIsLocal_11 b b').1) hHbasis_7
  have hSubmodEq_91 : 𝒢.mvPIffEval u' ξ = sm69⁻¹ * 𝒢.mvPIffEval u ξ := by
    rw [← hSubmodEq_134]; exact 𝒢.sumEqMul_12 ComapEqIsGaloisCond u ξ (fun b b' => (hIsLocal_11 b b').1) hHbasis_4
  have hrv : 𝒢.mvPIffEval matrixEq_263 ξ = SgSm⁻¹ * 𝒢.mvPIffEval v ξ := by
    rw [← hElimEq_44]; exact 𝒢.sumEqMul_12 elim6 v ξ (fun k i => (hIsLocal_9 k i).1) hHbasis_6
  have hgvImpl : ∀ b m, 𝒢.z.val (u' b (f m) / f m) = (sm69⁻¹ * 𝒢.mvPIffEval u f) b m / (𝒢.z.val ∘ f) m :=
    fun b m => by
      rw [(mvPolyEq_17 𝒢.z 𝒢.isLocal (hIsLocal b m).1 (hfA m).1 (hfA m).2).2, ← hrf]; rfl
  have hqv : ∀ b l, 𝒢.z.val (u' b (ξ l) / ξ l) = (sm69⁻¹ * 𝒢.mvPIffEval u ξ) b l / 𝒢.z.val (ξ l) :=
    fun b l => by
      rw [(mvPolyEq_17 𝒢.z 𝒢.isLocal (hIsLocal_4 b l).1 (hAMembership_2 l).1 (hAMembership_2 l).2).2, ← hSubmodEq_91]; rfl
  have hAlgebraMapCoeff : ∀ k l, 𝒢.z.val (W k l) = (SgSm⁻¹ * 𝒢.mvPIffEval v ξ) k l / (𝒢.z.val ∘ ξ) l := fun k l => by
    simp only [hWdef]
    rw [(mvPolyEq_17 𝒢.z 𝒢.isLocal (hMatrixEqEq_10 k l).1 (hAMembership_2 l).1 (hAMembership_2 l).2).2, ← hrv]; rfl
  have hhv : ∀ b l, 𝒢.z.val (h b l) = (sm69⁻¹ * 𝒢.mvPIffEval u ξ) b l / 𝒢.z.val (ξ l) -
      ∑ k, (sm69⁻¹ * 𝒢.mvPIffEval u ξ) b (hMap_311 k) / 𝒢.z.val (ξ (hMap_311 k)) *
        ((SgSm⁻¹ * 𝒢.mvPIffEval v ξ) k l / 𝒢.z.val (ξ l)) := fun b l => by
    have hm : ∀ k, u' b (ξ (hMap_311 k)) / ξ (hMap_311 k) * W k l ∈ 𝒢.z.A := fun k =>
      𝒢.z.A.mul_mem (hMulLeM b (hMap_311 k)).1 (extAux_6 k l).1
    simp only [isLocalAux]
    rw [valuationBound_11 𝒢.z (hMulLeM b l).1 (algebraMapEqSum 𝒢.z _ _ fun k _ => hm k).1,
      (algebraMapEqSum 𝒢.z _ _ fun k _ => hm k).2, hqv]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [algMap2 𝒢.z (hMulLeM b (hMap_311 k)).1 (extAux_6 k l).1, hqv, hAlgebraMapCoeff]
    rfl
  set C' : Fin r → F := -((fun k => ((Rat.cast ∘ C) ᵥ* 𝒢.mvPIffEval u ξ) (hMap_311 k) / 𝒢.z.val (ξ (hMap_311 k))) ᵥ*
    SgSm⁻¹) with hC'
  have hGAux_3 : ∀ l, B C' l = ∑ b, A (If b) * 𝒢.z.val (h b l) := fun l => by
    have e := matrixEq_659 (𝒢.z.val ∘ f) (𝒢.z.val ∘ ξ) (𝒢.mvPIffEval u f) (𝒢.mvPIffEval u ξ) (𝒢.mvPIffEval v ξ) If
      hMap_311 hIf (Rat.cast ∘ C) l
    simp only [Function.comp_apply] at e
    simp only [B, A, hhv]
    rw [← hZAux] at e
    rw [← boundedDegree_139] at e
    exact e
  have hgb : ∀ b m, w (𝒢.z.val (u' b (f m) / f m)) ≤ 1 := fun b m => by rw [hgvImpl]; exact hUniformPoints_4 b m
  have hsizeAux_2 : ∀ k l, w (𝒢.z.val (W k l)) ≤ 1 := fun k l => by rw [hAlgebraMapCoeff]; exact hUniformPoints_6 k l
  have hValSubringAlg_2 : ∀ O : ValuationSubring (AlgebraicClosure 𝒢.K),
      (∀ q : ℚ, (q : AlgebraicClosure 𝒢.K) ∈ O) →
      ∀ j : ℕ, 0 < j → j ≤ logAux_15 r a → O.valuation (j : AlgebraicClosure 𝒢.K) = 1 :=
    fun O hQ j hj _ => by
      have h1 : (j : AlgebraicClosure 𝒢.K) ∈ O := by simp
      have h2 : (j : AlgebraicClosure 𝒢.K)⁻¹ ∈ O := by simpa using hQ (j : ℚ)⁻¹
      have hj0 : (j : AlgebraicClosure 𝒢.K) ≠ 0 := by exact_mod_cast hj.ne'
      have h1Impl := (O.valuation_le_one_iff _).mpr h1
      have h2' := (O.valuation_le_one_iff _).mpr h2
      refine le_antisymm h1Impl (not_lt.mp fun hlt => ?_)
      have := mul_lt_one_of_lt_of_le hlt h2'
      rw [← map_mul, mul_inv_cancel₀ hj0, map_one] at this
      exact lt_irrefl _ this
  refine ⟨fun d hd hA => ⟨C', fun l => ?_⟩, fun q hq hnq hna hwq hA => ⟨C', fun l => ?_⟩⟩
  ·
    have hbound : ∀ b, w (𝒢.z.val (h b l)) ≤ (X : ℝ) ^ ((d + 1) * size (ConstantCoeffRingHomCond + dimA a' 4)) := by
      intro b
      set y' : Fin N ⊕ (Fin r × ι) → 𝒢.K :=
        Sum.elim (fun m => u' b (f m) / f m) (fun p => W p.1 p.2) with hy'
      have hint : IsIntegral (Algebra.adjoin ℚ (Set.range y')) (h b l) :=
        isIntegralAdjoin_35 y' (h b l) fun O hQ hO =>
          algebraMapMemO_7 𝒢 hsatAux hValueNeZero_17 extAux_5 (u' b) hMap_311 W hW O (hValSubringAlg_2 O hQ)
            (fun m => hO (Sum.inl m)) (fun k l' => hO (Sum.inr (k, l'))) l
      have hμ : card (Fin N ⊕ (Fin r × ι)) ≤ a' := by
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        exact addBound_395 (by simpa using hfU.1) hTopologicalSpaceEq.1 (by omega) hb2
      refine hIB F 𝒢 a' X ConstantCoeffRingHomCond d _ y' (h b l) w hHbasis (by omega) hX hμ ?_ (hHMemR b l) hint hd ?_
      · rintro (m | ⟨k, l'⟩)
        · exact primesCond_5 (by omega) (hMulBound_24 b m)
        · exact primesCond_5 (by omega) (extAux_6 k l')
      · rintro (m | ⟨k, l'⟩)
        · exact hgb b m
        · exact hsizeAux_2 k l'
    have hS : card β * X ^ ((d + 1) * size (ConstantCoeffRingHomCond + dimA a' 4)) ≤
        (X ^ size (L + dimA a' 6)) ^ (d + 1) := by
      set S := size (ConstantCoeffRingHomCond + dimA a' 4)
      have h1 : card β ≤ X ^ S := nLeSize hX (by rw [← hc4Impl]; omega)
      have h2 : 2 * S ≤ size (L + dimA a' 6) :=
        (sizeBound_14 _).trans (sizeBound_2 (by rw [← hc4Impl, ← hc6Impl]; omega))
      calc card β * X ^ ((d + 1) * S) ≤ X ^ S * X ^ ((d + 1) * S) := Nat.mul_le_mul_right _ h1
        _ = X ^ (S + (d + 1) * S) := (pow_add _ _ _).symm
        _ ≤ X ^ ((d + 1) * size (L + dimA a' 6)) := Nat.pow_le_pow_right (by omega) (by
          have e0 : S ≤ (d + 1) * S := Nat.le_mul_of_pos_left S (Nat.succ_pos d)
          have e1 : (d + 1) * (2 * S) = (d + 1) * S + (d + 1) * S := by ring
          have e2 : (d + 1) * (2 * S) ≤ (d + 1) * size (L + dimA a' 6) := Nat.mul_le_mul_left _ h2
          omega)
        _ = (X ^ size (L + dimA a' 6)) ^ (d + 1) := by rw [← pow_mul, mul_comm]
    rw [hGAux_3]
    calc w (∑ b, A (If b) * 𝒢.z.val (h b l)) ≤ ∑ b, w (A (If b) * 𝒢.z.val (h b l)) :=
          AbsoluteValue.sum_le _ _ _
      _ ≤ ∑ _b : β, (X : ℝ) ^ ((d + 1) * size (ConstantCoeffRingHomCond + dimA a' 4)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [map_mul]
          exact (mul_le_of_le_one_left (w.nonneg _) (hA (If b))).trans (hbound b)
      _ = (card β : ℝ) * (X : ℝ) ^ ((d + 1) * size (ConstantCoeffRingHomCond + dimA a' 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by exact_mod_cast hS
  ·
    obtain ⟨O, 𝒲, -, hO⟩ := hPW 𝒢.K F 𝒢.z (logAux_15 r a) q 0 w 𝒢.isLocal hq (by omega) hna hwq
      (by simp)
    have hAlgebraMapEq_112 : ∀ g ∈ 𝒢.z.A, (w (𝒢.z.val g) ≤ 1 ↔ algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) g ∈ O) :=
      fun g hg => (hO g hg).1
    have hh1Impl : ∀ b, w (𝒢.z.val (h b l)) ≤ 1 := fun b =>
      (hAlgebraMapEq_112 _ (hHMemR b l).1).mpr (algebraMapMemO_7 𝒢 hsatAux hValueNeZero_17 extAux_5 (u' b) hMap_311 W hW O 𝒲.nat
        (fun m => (hAlgebraMapEq_112 _ (hMulBound_24 b m).1).mp (hgb b m)) (fun k l' => (hAlgebraMapEq_112 _ (extAux_6 k l').1).mp (hsizeAux_2 k l'))
        l)
    rw [hGAux_3]
    refine sumLeOne_3 w hna _ _ fun b _ => ?_
    rw [map_mul]
    exact (mul_le_mul (hA (If b)) (hh1Impl b) (w.nonneg _) zero_le_one).trans (one_mul 1).le
end Arithmetic.V.SharpForm
end
end

/- P.M00819 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Arithmetic.V.EffectiveForm
open Fintype (card)
/-- 证明条件 𝒢.MidMask a X L₁ k₁。 -/ private theorem sizeLeRfl {F : Type} [Field F] (𝒢 : Germ F) {a X L L₁ k k₁ : ℕ} (h : 𝒢.MidMask a X L k)
    (hL : L ≤ L₁) (hc : L₁ + dimA a k₁ ≤ L + dimA a k) : 𝒢.MidMask a X L₁ k₁ :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs =>
    h.2.2.2 H hH (sizeAux_2 (by have := h.2.2.1; omega) le_rfl (sizeBound_2 hc) hs)⟩
/-- 证明 a ≤ logAux_15 r a。 -/ private theorem aBound (r a : ℕ) : a ≤ logAux_15 r a := by
  unfold logAux_15
  refine (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a).le.trans
    (Nat.pow_le_pow_right (by norm_num) ?_)
  exact (by omega : Nat.log 2 a + 1 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))
/-- 归纳得 2 * n ≤ 2 ^ n。 -/ private theorem mulLePow_11 (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := n)
    omega
section hbasisAux_4
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ) {q : ℕ}
/-- 证明 w (n : F) ≤ 1。 -/ private theorem oneBound_301 (hw : IsNonarchimedean w) (n : ℤ) : w (n : F) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => by simp) 
/-- 证明 w (m : F) = 1。 -/ private theorem oneEq_471 (hq : q.Prime) (hw : IsNonarchimedean w) (hwq : w q < 1)
    (m : ℤ) (hm : ¬ (q : ℤ) ∣ m) : w (m : F) = 1 := by
  have hp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  obtain ⟨x, y, hxy⟩ := (Irreducible.coprime_iff_not_dvd hp.irreducible).mpr hm
  have h1 : ((x : F) * q + (y : F) * m) = 1 := by
    have := congrArg (Int.cast : ℤ → F) hxy
    push_cast at this
    exact this
  have h2 : (1 : ℝ) ≤ max (w ((x : F) * q)) (w ((y : F) * m)) := by
    have := hw ((x : F) * q) ((y : F) * m)
    rw [h1, map_one] at this
    exact this
  have h3 : w ((x : F) * q) < 1 := by
    rw [map_mul]
    calc w (x : F) * w q ≤ 1 * w q := by
          gcongr
          exact oneBound_301 w hw x
      _ < 1 := by simpa using hwq
  have h4 : 1 ≤ w ((y : F) * m) := by
    rcases le_max_iff.mp h2 with h | h
    · exact absurd h (not_le.mpr h3)
    · exact h
  have h5 : w ((y : F) * m) ≤ w (m : F) := by
    rw [map_mul]
    calc w (y : F) * w m ≤ 1 * w m := by
          gcongr
          exact oneBound_301 w hw y
      _ = w m := one_mul _
  exact le_antisymm (oneBound_301 w hw m) (h4.trans h5)
/-- 选取 k 使 w (n : F) = w q ^ k。 -/ private theorem powEq_1115 (hq : q.Prime) (hw : IsNonarchimedean w) (hwq : w q < 1)
    (n : ℤ) (hn : n ≠ 0) : ∃ k : ℕ, w (n : F) = w q ^ k := by
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hn) q
    hq.one_lt.ne'
  refine ⟨k, ?_⟩
  have habs : w (n : F) = w ((n.natAbs : ℤ) : F) := by
    rcases Int.natAbs_eq n with h | h
    · rw [← h]
    · conv_lhs => rw [h]
      simp
  have hm' : ¬ (q : ℤ) ∣ (m : ℤ) := by exact_mod_cast hm
  rw [habs, he]
  push_cast
  have h1 := oneEq_471 w hq hw hwq m hm'
  push_cast at h1
  rw [map_mul, map_pow, h1, mul_one]
/-- 选取 e 使 w (c : F) = w q ^ e。 -/ private theorem powEq_990 [CharZero F] (hq : q.Prime) (hw : IsNonarchimedean w)
    (hwq : w q < 1) (c : ℚ)
    (hc : c ≠ 0) : ∃ e : ℤ, w (c : F) = w q ^ e := by
  obtain ⟨k₁, h₁⟩ := powEq_1115 w hq hw hwq c.num (Rat.num_ne_zero.mpr hc)
  obtain ⟨k₂, h₂⟩ := powEq_1115 w hq hw hwq c.den (by exact_mod_cast c.den_nz)
  have hq0Aux : w (q : F) ≠ 0 := by
    simp [hq.ne_zero]
  refine ⟨(k₁ : ℤ) - k₂, ?_⟩
  have hc' : (c : F) = (c.num : F) / ((c.den : ℤ) : F) := by
    push_cast
    exact_mod_cast (Rat.num_div_den c).symm
  rw [hc', map_div₀, h₁, h₂, zpow_sub₀ hq0Aux]
  simp
end hbasisAux_4
/-- 证明 x⁻¹ ∈ z.A 等条件。 -/ private theorem mulInvCancelEqInvOfMulEqOneRightMem {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F)
    (hz : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) :
    x⁻¹ ∈ z.A ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hi := hz x hx h
  have hx0 : x ≠ 0 := by rintro rfl; exact h (valEqZero2 z)
  refine ⟨hi, ?_⟩
  have := algMap2 z hx hi
  rw [mul_inv_cancel₀ hx0, valEqOne] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)
/-- 证明 (c : K) ∈ z.A ∧ z.val (c : K) = c。 -/ private theorem cEq {K F : Type} [Field K] [Field F] [CharZero F] (z : Arithmetic.V.PtA K F)
    (hz : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) (c : ℚ) : (c : K) ∈ z.A ∧ z.val (c : K) = c := by
  have hd : ((c.den : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have hRangeNotMem : z.val ((c.den : ℤ) : K) ≠ 0 := by
    rw [padicValIntEq]; exact_mod_cast c.den_nz
  obtain ⟨hi, hiv⟩ := mulInvCancelEqInvOfMulEqOneRightMem z hz hd hRangeNotMem
  have hn : ((c.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have e : (c : K) = ((c.num : ℤ) : K) * ((c.den : ℤ) : K)⁻¹ := by
    push_cast; rw [Rat.cast_def c, div_eq_mul_inv]
  rw [e]
  refine ⟨z.A.mul_mem hn hi, ?_⟩
  rw [algMap2 z hn hi, hiv, padicValIntEq, padicValIntEq]
  push_cast; rw [Rat.cast_def c, div_eq_mul_inv]
/-- 证明所列各项条件。 -/ private theorem matrixSubtypeMem {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PtA K F)
    (hz : Arithmetic.V.EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) {μ : Type} [Fintype μ] [DecidableEq μ] (M : Matrix μ μ K)
    (hM : ∀ i j, M i j ∈ z.A) (hdetAux : (M.map z.val).det ≠ 0) :
    (∀ i j, M⁻¹ i j ∈ z.A) ∧ M⁻¹.map z.val = (M.map z.val)⁻¹ := by
  set MA : Matrix μ μ z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩ with hCoeffEqMulPos
  have hsub : MA.map z.A.subtype = M := by ext i j; rfl
  have hGenEq : MA.map z.φ = M.map z.val := by
    ext i j; exact (eval13 z ⟨M i j, hM i j⟩).symm
  have hdetA : z.φ MA.det ≠ 0 := by
    rw [RingHom.map_det]; exact (show (MA.map z.φ).det ≠ 0 by rw [hGenEq]; exact hdetAux)
  have hFinrankLeFactorial : (MA.det : K) ∈ z.A := MA.det.2
  have hRangeNotMem : z.val (MA.det : K) ≠ 0 := by rw [eval13]; exact hdetA
  obtain ⟨hi, -⟩ := mulInvCancelEqInvOfMulEqOneRightMem z hz hFinrankLeFactorial hRangeNotMem
  have hd0Aux : (MA.det : K) ≠ 0 := by intro h; apply hRangeNotMem; rw [h]; exact valEqZero2 z
  have hunit : IsUnit MA.det := by
    refine IsUnit.of_mul_eq_one (b := ⟨(MA.det : K)⁻¹, hi⟩) ?_
    apply Subtype.ext
    simp [mul_inv_cancel₀ hd0Aux]
  have hmul : MA * MA⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have h1 : M * (MA⁻¹).map z.A.subtype = 1 := by
    rw [← hsub, ← Matrix.map_mul, hmul, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : M.map z.val * (MA⁻¹).map z.φ = 1 := by
    rw [← hGenEq, ← Matrix.map_mul, hmul, Matrix.map_one _ (map_zero _) (map_one _)]
  have e1 : M⁻¹ = (MA⁻¹).map z.A.subtype := Matrix.inv_eq_right_inv h1
  have e2 : (M.map z.val)⁻¹ = (MA⁻¹).map z.φ := Matrix.inv_eq_right_inv h2
  refine ⟨fun i j => by rw [e1]; exact (MA⁻¹ i j).2, ?_⟩
  rw [e1, e2]
  ext i j
  simp [eval13]
/-- 证明条件 GermCond_13。 -/ theorem hbasisUnfold : GermCond_13 := by
  intro extAux_5 uniformPoints_4 updateAux_19 _ finrankAux_22 hPW F _ _ 𝒢 a a' X L r N ι γ β _ _ _ ξ y I v u τ hsetAux f _ hfU _ hsatAux
  obtain ⟨hb2, -, pNat_3, hTopologicalSpaceEq, hbasis, hγ, hy, hMulNeMulNeZero_3, -, hjacImpl, -, -⟩ := hsetAux
  unfold Germ.AbsValCastCond_2
  intro w C subringAux_25 logMax_2 q hq hqa hw hwq ρ hρ hfe
  have hHbasis : 𝒢.s ≤ a' := pNat_3.1
  have hHbasis_2 : a' ≤ L := pNat_3.2.1
  have hX : 2 ≤ X := pNat_3.2.2.1
  set constantCoeffEqAdd := logAux_15 r a with hsbAux
  have hPowEqLeSelfPow_70 : constantCoeffEqAdd ≤ constantCoeffEqAdd ^ 2 := Nat.le_self_pow (by norm_num) constantCoeffEqAdd
  have hLeRflEq_4 : a ≤ a' := (aBound r a).trans (hPowEqLeSelfPow_70.trans hb2)
  have hbq : constantCoeffEqAdd < q := by omega
  have hrs : r + card β = 𝒢.s := by simpa using hbasis.2
  have hz := 𝒢.isLocal
  have hvT : ∀ i j, 𝒢.CoeffEvalH X L (v i (𝒢.T j)) := fun i j => hbasis.1.2 (Sum.inl i) j
  have logNumField_3 : ∀ i j, 𝒢.CoeffEvalH X L (u i (𝒢.T j)) := fun i j => hbasis.1.2 (Sum.inr i) j
  have hAddCommEq : dimA a' 1 ≤ dimA a' 2 := dimBound_2 a' (by norm_num)
  have hProdsEqCardImageLe : 2 * dimA a' 2 ≤ dimA a' 3 := dimBound_6 a' 2
  have hDimEqDimBound_6 : dimA a' 3 ≤ dimA a' 6 := dimBound_2 a' (by norm_num)
  have c0 : dimA a' 0 = 1 := by simp [dimA]
  have hDimEqDimPos : 0 < dimA a' 1 := dimPos a' 1
  have hLeRflEq_16 : 𝒢.MidMask a' X L 2 := sizeLeRfl 𝒢 pNat_3 le_rfl (by omega)
  have hDimEq_21 : 𝒢.MidMask a' X (L + dimA a' 1) 2 := sizeLeRfl 𝒢 pNat_3 (by omega) (by omega)
  have hDimEq_16 : 𝒢.MidMask a' X (L + dimA a' 1) 0 := sizeLeRfl 𝒢 pNat_3 (by omega) (by rw [c0]; omega)
  have hLeRflEq_19 : 𝒢.MidMask a' X L 3 := sizeLeRfl 𝒢 pNat_3 le_rfl (by omega)
  have hAMembership_2 : ∀ l, ξ l ∈ 𝒢.z.A := fun l => (hTopologicalSpaceEq.2 l).1.1
  have hToPairEq : ∀ l, 𝒢.z.val (ξ l) ≠ 0 := fun l => (hTopologicalSpaceEq.2 l).2
  have hfA : ∀ l, f l ∈ 𝒢.z.A := fun l => (hfU.2 l).1.1
  have hfv : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (hfU.2 l).2
  have hHbasis_6 : ∀ i l, v i (ξ l) ∈ 𝒢.z.A := fun i l =>
    ((updateAux_19 F 𝒢 a' X L).2.2.2.2.2.1 (ξ l) (v i) hLeRflEq_16 (hTopologicalSpaceEq.2 l).1 (hvT i)).1
  have hHbasis_4 : ∀ i l, u i (ξ l) ∈ 𝒢.z.A := fun i l =>
    ((updateAux_19 F 𝒢 a' X L).2.2.2.2.2.1 (ξ l) (u i) hLeRflEq_16 (hTopologicalSpaceEq.2 l).1 (logNumField_3 i)).1
  have hHbasis_7 : ∀ i l, u i (f l) ∈ 𝒢.z.A := fun i l =>
    ((updateAux_19 F 𝒢 a' X (L + dimA a' 1)).2.2.2.2.2.1 (f l) (u i) hDimEq_21 (hfU.2 l).1
      (fun j => 𝒢.sizedAux_2 (by omega) le_rfl (by omega) (logNumField_3 i j))).1
  have hCEqEq_2 : ∀ c : ℚ, (c : 𝒢.K) ∈ 𝒢.z.A := fun c => (cEq 𝒢.z hz c).1
  have hOnePointEq_3 : ∀ c : ℚ, 𝒢.z.val (c : 𝒢.K) = c := fun c => (cEq 𝒢.z hz c).2
  have injectiveAux_272 : ∀ l, (ξ l)⁻¹ ∈ 𝒢.z.A ∧ 𝒢.z.val (ξ l)⁻¹ = (𝒢.z.val (ξ l))⁻¹ := fun l =>
    mulInvCancelEqInvOfMulEqOneRightMem 𝒢.z hz (hAMembership_2 l) (hToPairEq l)
  have hfi : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A ∧ 𝒢.z.val (f l)⁻¹ = (𝒢.z.val (f l))⁻¹ := fun l =>
    mulInvCancelEqInvOfMulEqOneRightMem 𝒢.z hz (hfA l) (hfv l)
  have hqA : ((q : ℕ) : 𝒢.K) ∈ 𝒢.z.A := natCast_mem 𝒢.z.A q
  have hq0Aux : (q : F) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hLamBd4 : w (((q * ρ : ℚ)) : F) ≤ 1 := by push_cast; exact hρ
  obtain ⟨O, 𝒲, hHbasis_20, hO⟩ := hPW 𝒢.K F 𝒢.z constantCoeffEqAdd q (q * ρ) w hz hq hbq hw hwq hLamBd4
  set ι' := algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) with hι'
  set d : Derivation ℚ 𝒢.K 𝒢.K := ∑ b, ((C b : ℚ) : 𝒢.K) • u b with hd
  have hSumEq_22 : ∀ g, d g = ∑ b, ((C b : ℚ) : 𝒢.K) * u b g := fun g => by simp [hd]
  obtain ⟨D₀, hFacE⟩ := extAux_5 𝒢.K d
  choose v' hv' using fun i => extAux_5 𝒢.K (v i)
  have hElimEqBy : ∀ k, 𝒢.CoeffEvalH X L (Sum.elim y (ξ ∘ I) k) := by
    rintro (k | k)
    · exact (hy k).1
    · exact (hTopologicalSpaceEq.2 (I k)).1
  have hLocGt : ∀ k, ∃ c : ℚ, 𝒢.z.val (Sum.elim y (ξ ∘ I) k) = c := by
    rintro (k | k)
    · exact (hy k).2
    · exact hMulNeMulNeZero_3 k
  choose ratFunc_6 hcY using hLocGt
  have hcard : card (γ ⊕ Fin r) ≤ 2 ^ a' := by
    rw [Fintype.card_sum, Fintype.card_fin]
    have := mulLePow_11 a'
    omega
  have finsuppSingle_53 : ∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, BddDegA constantCoeffEqAdd P →
      Arithmetic.submoduleMatrix.NumberFieldSide.MatDer X (size L) P := by
    intro P hP
    have hSizeEq_20 : constantCoeffEqAdd ≤ size L := (hPowEqLeSelfPow_70.trans hb2).trans (hHbasis_2.trans (szBd3 L))
    refine ⟨hP.1.trans hSizeEq_20, ?_⟩
    calc Arithmetic.submoduleMatrix.NumberFieldSide.supportCoeff P ≤ 2 ^ constantCoeffEqAdd := hP.2
      _ ≤ X ^ constantCoeffEqAdd := Nat.pow_le_pow_left (by omega) _
      _ ≤ X ^ size L := Nat.pow_le_pow_right (by omega) hSizeEq_20
  have coeffAux_61 : ∀ P : MvPolynomial (γ ⊕ Fin r) ℤ, BddDegA constantCoeffEqAdd P →
      ι' (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) = 0 ∨
        ι' (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) ∈ 𝒲.H := by
    intro P hP
    have hreg := (updateAux_19 F 𝒢 a' X L).2.2.2.1 (γ ⊕ Fin r) (Sum.elim y (ξ ∘ I)) P hHbasis hHbasis_2 hX hcard
      hElimEqBy (finsuppSingle_53 P hP)
    by_cases h0 : MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P = 0
    · left; rw [h0, map_zero]
    right
    have hv0Aux := ((updateAux_19 F 𝒢 a' X (L + dimA a' 1)).2.2.2.2.1 _ hDimEq_16 hreg).1 h0
    have hvalAux : 𝒢.z.val (MvPolynomial.aeval (Sum.elim y (ξ ∘ I)) P) =
        ((MvPolynomial.aeval ratFunc_6 P : ℚ) : F) := by
      rw [(mvPolyEq_3 𝒢.z _ (fun k => (hElimEqBy k).1) P).2]
      have : 𝒢.z.val ∘ Sum.elim y (ξ ∘ I) = (algebraMap ℚ F).toIntAlgHom ∘ ratFunc_6 := by
        ext k; simp [hcY k]
      rw [this]
      exact (MvPolynomial.comp_aeval_apply ratFunc_6 (algebraMap ℚ F).toIntAlgHom P).symm
    have hc0 : MvPolynomial.aeval ratFunc_6 P ≠ 0 := by
      intro h; apply hv0Aux; rw [hvalAux, h, Rat.cast_zero]
    obtain ⟨e, he⟩ := powEq_990 w hq hw hwq _ hc0
    exact ((hO _ hreg.1).2.2 e (by rw [hvalAux]; exact he)).1
  have hNeZeroIffDistinct_4 : 0 ≤ w q := by positivity
  have hEvalEqNorm : ∀ l, 𝒲.SuccH ((q : AlgebraicClosure 𝒢.K) • D₀) (ι' (f l)) := by
    intro l
    right
    obtain ⟨e, he, hae⟩ := hfe l
    obtain ⟨hH, hch⟩ := (hO (f l) (hfA l)).2.2 e he
    refine ⟨hH, ?_⟩
    have hHbasis_3 : d (f l) ∈ 𝒢.z.A ∧
        𝒢.z.val (d (f l)) = ∑ b, (C b : F) * 𝒢.z.val (u b (f l)) := by
      rw [hSumEq_22]
      have := algebraMapEqSum 𝒢.z Finset.univ (fun b => ((C b : ℚ) : 𝒢.K) * u b (f l))
        (fun b _ => 𝒢.z.A.mul_mem (hCEqEq_2 _) (hHbasis_7 b l))
      refine ⟨this.1, this.2.trans ?_⟩
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [algMap2 𝒢.z (hCEqEq_2 _) (hHbasis_7 b l), hOnePointEq_3]
    have hm1 : d (f l) * (f l)⁻¹ ∈ 𝒢.z.A := 𝒢.z.A.mul_mem hHbasis_3.1 (hfi l).1
    have hm2Aux : d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K) ∈ 𝒢.z.A := 𝒢.z.A.sub_mem hm1 (hCEqEq_2 _)
    have hgA : (q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K)) ∈ 𝒢.z.A :=
      𝒢.z.A.mul_mem hqA hm2Aux
    have hgvImpl : 𝒢.z.val ((q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K))) =
        q * (subringAux_25 l - ρ * e) := by
      rw [algMap2 𝒢.z hqA hm2Aux, padicValNatEq, valuationBound_11 𝒢.z hm1 (hCEqEq_2 _), algMap2 𝒢.z hHbasis_3.1 (hfi l).1,
        hHbasis_3.2, (hfi l).2, hOnePointEq_3]
      simp only [subringAux_25, Matrix.vecMul, dotProduct, Germ.mvPIffEval, Matrix.of_apply, Function.comp_apply]
      push_cast
      ring
    have hlt : O.valuation (ι' ((q : 𝒢.K) * (d (f l) * (f l)⁻¹ - ((ρ * e : ℚ) : 𝒢.K)))) < 1 := by
      rw [← (hO _ hgA).2.1, hgvImpl, map_mul]
      calc w q * w (subringAux_25 l - ρ * e) ≤ w q * 1 := by gcongr
        _ < 1 := by simpa using hwq
    have rEqZero : ι' (f l) ≠ 0 := by
      rw [map_ne_zero]
      intro h; apply hfv l; rw [h, valEqZero2]
    convert hlt using 2
    rw [hch, Derivation.smul_apply, hFacE]
    simp only [map_mul, map_sub, map_inv₀, map_natCast, map_ratCast, smul_eq_mul]
    push_cast
    field_simp
    rfl
  obtain ⟨c, hc⟩ := hsatAux v' hv' O 𝒲 ((q : AlgebraicClosure 𝒢.K) • D₀) coeffAux_61 hEvalEqNorm
  have hHbasisEq : 𝒢.LeadInlCarrier X L v := ⟨hbasis.1.1.comp Sum.inl Sum.inl_injective, fun i j => hvT i j⟩
  have isAlgAux_152 : r ≤ a' := by omega
  have hUt : 𝒢.NormalizedUnitProximity a' X L (ξ ∘ I) := ⟨by simpa using isAlgAux_152, fun k => hTopologicalSpaceEq.2 (I k)⟩
  obtain ⟨P₀, hP₀⟩ := finrankAux_22 F 𝒢 a' X L (Fin r) (ξ ∘ I) v hLeRflEq_19 hUt hHbasisEq hjacImpl
  have hOnePointDistinct := hP₀.2.2.1
  have hLinearIndependentEqBy_19 : LinearIndependent F (𝒢.mvPIffEval v ξ).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g ᵥ* matrixAux_80 (𝒢.z.val ∘ (ξ ∘ I)) (𝒢.mvPIffEval v (ξ ∘ I)) id = 0 := by
      ext k
      have := congrFun hg (I k)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row,
        Germ.mvPIffEval, Matrix.of_apply] at this
      simp only [Matrix.vecMul, dotProduct, matrixAux_80, Matrix.of_apply, Germ.mvPIffEval,
        Function.comp_apply,
        id, Pi.zero_apply]
      simp_rw [mul_div_assoc']
      rw [← Finset.sum_div, this, zero_div]
    exact fun i => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hOnePointDistinct h0) i
  obtain ⟨J, hUniformPoints_5, hUniformPoints_7⟩ := uniformPoints_4 F ι (Fin r) w (fun l => 𝒢.z.val (ξ l)) (𝒢.mvPIffEval v ξ) hToPairEq hLinearIndependentEqBy_19
  set addCasesSym : Matrix (Fin r) ι 𝒢.K := Matrix.of fun i l => v i (ξ l) * (ξ l)⁻¹ with maximalIdealVal_2
  have hMulMemEq_8 : ∀ i l, addCasesSym i l ∈ 𝒢.z.A := fun i l => 𝒢.z.A.mul_mem (hHbasis_6 i l) (injectiveAux_272 l).1
  have hHbasis_11 : ∀ i l, 𝒢.z.val (addCasesSym i l) = 𝒢.mvPIffEval v ξ i l / 𝒢.z.val (ξ l) := by
    intro i l
    simp only [maximalIdealVal_2, Matrix.of_apply]
    rw [algMap2 𝒢.z (hHbasis_6 i l) (injectiveAux_272 l).1, (injectiveAux_272 l).2, div_eq_mul_inv]
    rfl
  set M : Matrix (Fin r) (Fin r) 𝒢.K := addCasesSym.submatrix id J with hM
  have hCoeffEqMulPos : ∀ i k, M i k ∈ 𝒢.z.A := fun i k => hMulMemEq_8 i (J k)
  have hToRingHomEqPoly : M.map 𝒢.z.val = matrixAux_80 (fun l => 𝒢.z.val (ξ l)) (𝒢.mvPIffEval v ξ) J := by
    ext i k
    simp only [hM, Matrix.map_apply, Matrix.submatrix_apply, id, matrixAux_80, Matrix.of_apply]
    exact hHbasis_11 i (J k)
  have hDetDistinct_13 : (M.map 𝒢.z.val).det ≠ 0 := hToRingHomEqPoly ▸ hUniformPoints_5
  obtain ⟨hHbasis_22, hHbasis_19⟩ := matrixSubtypeMem 𝒢.z hz M hCoeffEqMulPos hDetDistinct_13
  have hDetDistinct_14 : M.det ≠ 0 := by
    intro h
    have := (detEqMatrix 𝒢.z M hCoeffEqMulPos).2
    rw [h, valEqZero2] at this
    exact hDetDistinct_13 this.symm
  have boundedDegree_139 : IsUnit M.det := isUnit_iff_ne_zero.mpr hDetDistinct_14
  have hFderivEq_2 : ∀ l, d (ξ l) ∈ 𝒢.z.A ∧
      𝒢.z.val (d (ξ l)) = ∑ b, (C b : F) * 𝒢.z.val (u b (ξ l)) := by
    intro l
    rw [hSumEq_22]
    have := algebraMapEqSum 𝒢.z Finset.univ (fun b => ((C b : ℚ) : 𝒢.K) * u b (ξ l))
      (fun b _ => 𝒢.z.A.mul_mem (hCEqEq_2 _) (hHbasis_4 b l))
    refine ⟨this.1, this.2.trans ?_⟩
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [algMap2 𝒢.z (hCEqEq_2 _) (hHbasis_4 b l), hOnePointEq_3]
  have hMulEqMulMem_2 : ∀ l, d (ξ l) * (ξ l)⁻¹ ∈ 𝒢.z.A := fun l => 𝒢.z.A.mul_mem (hFderivEq_2 l).1 (injectiveAux_272 l).1
  choose analyticAtEqFderivGt hbasisAux_3 using fun l => hHbasis_20 (ι' (ξ l))
  set g : Fin r → 𝒢.K := fun k => ((analyticAtEqFderivGt (J k) : ℚ) : 𝒢.K) - q * (d (ξ (J k)) * (ξ (J k))⁻¹) with hg
  set c₀ : Fin r → 𝒢.K := g ᵥ* M⁻¹ with hc₀
  set G : ι → 𝒢.K := fun l => q * (d (ξ l) * (ξ l)⁻¹) + ∑ i, c₀ i * addCasesSym i l with hG
  set mat2 : Matrix (Fin r) ι 𝒢.K := M⁻¹ * addCasesSym with hMatrixBound_9
  have hgA : ∀ k, g k ∈ 𝒢.z.A := fun k => 𝒢.z.A.sub_mem (hCEqEq_2 _) (𝒢.z.A.mul_mem hqA (hMulEqMulMem_2 _))
  have hHbasis_10 : ∀ i, c₀ i ∈ 𝒢.z.A := fun i => by
    simp only [hc₀, Matrix.vecMul, dotProduct]
    exact 𝒢.z.A.sum_mem fun k _ => 𝒢.z.A.mul_mem (hgA k) (hHbasis_22 k i)
  have encodeAux_10 : ∀ l, G l ∈ 𝒢.z.A := fun l => 𝒢.z.A.add_mem (𝒢.z.A.mul_mem hqA (hMulEqMulMem_2 l))
    (𝒢.z.A.sum_mem fun i _ => 𝒢.z.A.mul_mem (hHbasis_10 i) (hMulMemEq_8 i l))
  have hNoetherian : ∀ k l, mat2 k l ∈ 𝒢.z.A := fun k l => by
    rw [hMatrixBound_9, Matrix.mul_apply]
    exact 𝒢.z.A.sum_mem fun i _ => 𝒢.z.A.mul_mem (hHbasis_22 k i) (hMulMemEq_8 i l)
  have aevalAux_81 : ∀ k l, 𝒢.z.val (mat2 k l) =
      ((matrixAux_80 (fun l => 𝒢.z.val (ξ l)) (𝒢.mvPIffEval v ξ) J)⁻¹ * 𝒢.mvPIffEval v ξ) k l / 𝒢.z.val (ξ l) := by
    intro k l
    have hs := algebraMapEqSum 𝒢.z Finset.univ (fun i => M⁻¹ k i * addCasesSym i l)
      (fun i _ => 𝒢.z.A.mul_mem (hHbasis_22 k i) (hMulMemEq_8 i l))
    rw [hMatrixBound_9, Matrix.mul_apply, hs.2, Matrix.mul_apply, Finset.sum_div, ← hToRingHomEqPoly, ← hHbasis_19]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [algMap2 𝒢.z (hHbasis_22 k i) (hMulMemEq_8 i l), hHbasis_11, Matrix.map_apply, mul_div_assoc]
  have hNO : ∀ k l, ι' (mat2 k l) ∈ O := fun k l =>
    ((hO _ (hNoetherian k l)).1).mp (by rw [aevalAux_81]; exact hUniformPoints_7 k l)
  have extAux_27 : addCasesSym = M * mat2 := by
    rw [hMatrixBound_9, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ boundedDegree_139, Matrix.one_mul]
  have hHbasis_8 : c₀ ᵥ* M = g := by
    rw [hc₀, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ boundedDegree_139, Matrix.vecMul_one]
  have hGLeJ : ∀ k, G (J k) = ((analyticAtEqFderivGt (J k) : ℚ) : 𝒢.K) := by
    intro k
    have h1 : ∑ i, c₀ i * addCasesSym i (J k) = (c₀ ᵥ* M) k := rfl
    simp only [hG]
    rw [h1, hHbasis_8, hg]
    ring
  set C' : Fin r → F := fun i => 𝒢.z.val (c₀ i) / q with hC'
  have hEq36 : ∀ l, 𝒢.z.val (G l) = q * logMax_2 C' l := by
    intro l
    have hs := algebraMapEqSum 𝒢.z Finset.univ (fun i => c₀ i * addCasesSym i l)
      (fun i _ => 𝒢.z.A.mul_mem (hHbasis_10 i) (hMulMemEq_8 i l))
    have e1 : 𝒢.z.val (G l) = q * (𝒢.z.val (d (ξ l)) * (𝒢.z.val (ξ l))⁻¹) +
        ∑ i, 𝒢.z.val (c₀ i) * (𝒢.mvPIffEval v ξ i l / 𝒢.z.val (ξ l)) := by
      simp only [hG]
      rw [addNeRat 𝒢.z (𝒢.z.A.mul_mem hqA (hMulEqMulMem_2 l)) hs.1, algMap2 𝒢.z hqA (hMulEqMulMem_2 l), padicValNatEq,
        algMap2 𝒢.z (hFderivEq_2 l).1 (injectiveAux_272 l).1, (injectiveAux_272 l).2, hs.2]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [algMap2 𝒢.z (hHbasis_10 i) (hMulMemEq_8 i l), hHbasis_11]
    rw [e1, (hFderivEq_2 l).2]
    simp only [logMax_2, hC', Matrix.vecMul, dotProduct, Pi.add_apply, Germ.mvPIffEval, Matrix.of_apply,
      Function.comp_apply]
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have hHbasis_12 : ∀ l, ι' (ξ l) ≠ 0 := fun l => by
    rw [map_ne_zero]
    intro h; apply hToPairEq l; rw [h, valEqZero2]
  set E : Derivation ℚ (AlgebraicClosure 𝒢.K) (AlgebraicClosure 𝒢.K) :=
    (q : AlgebraicClosure 𝒢.K) • D₀ + ∑ i, c i • v' i with hE
  have hclAux : ∀ l, ι' (ξ l) ∈ 𝒲.H ∧
      O.valuation (E (ι' (ξ l)) / ι' (ξ l) - 𝒲.ch (ι' (ξ l))) < 1 := fun l =>
    (hc l).resolve_left (hHbasis_12 l)
  set η : ι → AlgebraicClosure 𝒢.K := fun l => E (ι' (ξ l)) / ι' (ξ l) - 𝒲.ch (ι' (ξ l)) with hη
  have hHbasis_5 : ∀ l, E (ι' (ξ l)) / ι' (ξ l) =
      q * ι' (d (ξ l) * (ξ l)⁻¹) + ∑ i, c i * ι' (addCasesSym i l) := by
    intro l
    have h1 : E (ι' (ξ l)) = q * ι' (d (ξ l)) + ∑ i, c i * ι' (v i (ξ l)) := by
      simp only [hE, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul]
      simp [hι', hFacE, hv']
    rw [h1, add_div, Finset.sum_div]
    simp only [maximalIdealVal_2, Matrix.of_apply, map_mul, map_inv₀]
    congr 1
    · field_simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
  have hSumEq_15 : ∀ l, ι' (G l) = q * ι' (d (ξ l) * (ξ l)⁻¹) + ∑ i, ι' (c₀ i) * ι' (addCasesSym i l) := by
    intro l
    simp only [hG, map_add, map_mul, map_sum, map_natCast]
  set Δ : Fin r → AlgebraicClosure 𝒢.K := fun i => c i - ι' (c₀ i) with hΔ
  have hdiff : ∀ l, E (ι' (ξ l)) / ι' (ξ l) - ι' (G l) = ∑ i, Δ i * ι' (addCasesSym i l) := by
    intro l
    rw [hHbasis_5, hSumEq_15]
    simp only [hΔ, sub_mul, Finset.sum_sub_distrib]
    ring
  have hIdealEq_13 : ∀ k, ∑ i, Δ i * ι' (M i k) = η (J k) := by
    intro k
    have h1 : ∀ i, M i k = addCasesSym i (J k) := fun i => rfl
    simp only [h1]
    rw [← hdiff (J k), hGLeJ k, map_ratCast, ← hbasisAux_3 (J k)]
  have hsplit : ∀ l, ∑ i, Δ i * ι' (addCasesSym i l) = ∑ k, η (J k) * ι' (mat2 k l) := by
    intro l
    have h1 : ∀ i, addCasesSym i l = ∑ k, M i k * mat2 k l := fun i => by
      rw [extAux_27, Matrix.mul_apply]
    simp only [h1, map_sum, map_mul, ← hIdealEq_13, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hmainA : ∀ l, ι' (G l) = 𝒲.ch (ι' (ξ l)) + (η l - ∑ k, η (J k) * ι' (mat2 k l)) := by
    intro l
    rw [← hsplit, ← hdiff]
    simp only [hη]
    ring
  have hsmImpl : ∀ l, O.valuation (η l - ∑ k, η (J k) * ι' (mat2 k l)) < 1 := by
    intro l
    have h1 : ∀ k, O.valuation (η (J k) * ι' (mat2 k l)) < 1 := fun k => by
      rw [map_mul]
      calc O.valuation (η (J k)) * O.valuation (ι' (mat2 k l)) ≤ O.valuation (η (J k)) * 1 := by
            gcongr
            exact O.valuation_le_one ⟨_, hNO k l⟩
        _ < 1 := by rw [mul_one]; exact (hclAux (J k)).2
    have h2 := Valuation.map_sum_lt O.valuation one_ne_zero (s := Finset.univ) (fun k _ => h1 k)
    calc O.valuation (η l - ∑ k, η (J k) * ι' (mat2 k l))
        ≤ max (O.valuation (η l)) (O.valuation (∑ k, η (J k) * ι' (mat2 k l))) :=
          Valuation.map_sub _ _ _
      _ < 1 := max_lt (hclAux l).2 h2
  refine ⟨C', fun l => ⟨?_, ?_⟩⟩
  · rw [← hEq36 l, (hO _ (encodeAux_10 l)).1, hmainA l]
    exact O.add_mem _ _ (𝒲.integral _ (hclAux l).1) (O.mem_of_valuation_le_one _ (hsmImpl l).le)
  · intro e he
    have hch := ((hO (ξ l) (hAMembership_2 l)).2.2 e he).2
    have hA2 : G l - (((q * ρ * e : ℚ)) : 𝒢.K) ∈ 𝒢.z.A := 𝒢.z.A.sub_mem (encodeAux_10 l) (hCEqEq_2 _)
    have hv2Aux : 𝒢.z.val (G l - (((q * ρ * e : ℚ)) : 𝒢.K)) = q * (logMax_2 C' l - ρ * e) := by
      rw [valuationBound_11 𝒢.z (encodeAux_10 l) (hCEqEq_2 _), hEq36, hOnePointEq_3]
      push_cast
      ring
    rw [← hv2Aux, (hO _ hA2).2.1, map_sub, map_ratCast, ← hch, hmainA l]
    simpa using hsmImpl l
end Arithmetic.V.SharpForm
end
end

/- P.M60427 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Fintype (card)
open Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
/-- 用矩阵定义 matrixAux_224。 -/ private def matrixAux_224 {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun a k => v a (t k) / t k
/-- 取值为 ∑ b, (matrixAux_224 v t)⁻¹ i b • v b。 -/ private def derivationAux_70 {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) (i : Fin r) : Derivation ℚ K K :=
  ∑ b, (matrixAux_224 v t)⁻¹ i b • v b
/-- 证明 (∑ b ∈ s, D b) g = ∑ b ∈ s, D b g。 -/ private theorem finset_sum_derivation_apply {K ι : Type} [Field K] [CharZero K] (s : Finset ι)
    (D : ι → Derivation ℚ K K) (g : K) : (∑ b ∈ s, D b) g = ∑ b ∈ s, D b g := by
  have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K)) D s) g
  simp only [Derivation.coeFnAddMonoidHom_apply] at this
  rw [this, Finset.sum_apply]
/-- 证明 t k 非零。 -/ private theorem valueNeZero_468 {K : Type} [Field K] [CharZero K] {r : ℕ}
    (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) (h : matrixDet_2 v t ≠ 0) (k : Fin r) : t k ≠ 0 := by
  intro hk
  apply h
  exact Matrix.det_eq_zero_of_column_eq_zero k fun a => by simp [hk]
/-- 证明条件 derivationAux_70。 -/ private theorem derivationEq_115 {K : Type} [Field K] [CharZero K] {r : ℕ}
    (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) (h : matrixDet_2 v t ≠ 0) (i k : Fin r) :
    derivationAux_70 v t i (t k) = if i = k then t k else 0 := by
  have hdetAux : IsUnit (matrixAux_224 v t).det := isUnit_iff_ne_zero.mpr h
  have hm := congrFun (congrFun (Matrix.nonsing_inv_mul _ hdetAux) i) k
  have hk := valueNeZero_468 v t h k
  have : derivationAux_70 v t i (t k) = ((matrixAux_224 v t)⁻¹ * matrixAux_224 v t) i k * t k := by
    rw [derivationAux_70, finset_sum_derivation_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [matrixAux_224, mul_assoc, div_mul_cancel₀ _ hk]
  rw [this, hm, Matrix.one_apply]
  split_ifs <;> simp
/-- 证明 derivationAux_70 v t i g = 0。 -/ private theorem derivationEqZero_13 {K : Type} [Field K] [CharZero K] {r : ℕ}
    (v : Fin r → Derivation ℚ K K)
    (t : Fin r → K) (g : K) (hg : ∀ i, v i g = 0) (i : Fin r) : derivationAux_70 v t i g = 0 := by
  rw [derivationAux_70, finset_sum_derivation_apply]
  simp [hg]
/-- 给出 subst (algebraMap K Ω ∘ p) G 的等价表达式。 -/ private theorem algebraMapEqMvPoly_8 {K Ω π κ : Type} [Field K] [Field Ω] [Algebra K Ω] (p : π → K)
    (G : MvPolynomial (π ⊕ κ) ℤ) :
    subst (algebraMap K Ω ∘ p) G = MvPolynomial.map (algebraMap K Ω) (subst p G) := by
  unfold subst
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P i hP => rw [map_mul, map_mul, map_mul, hP]; rcases i with i | i <;> simp
/-- 证明条件 MvPolyBddDegreeCond_4。 -/ private theorem algebraMapAux_27 {K Ω γ κ ι : Type} [Field K] [Field Ω] [Algebra K Ω] (a : ℕ)
    (y : γ → K) (t : κ → K) (ξ : ι → K) (h : MvPolyBddDegreeCond_4 a y t ξ) :
    MvPolyBddDegreeCond_4 a (algebraMap K Ω ∘ y) (algebraMap K Ω ∘ t) (algebraMap K Ω ∘ ξ) := by
  intro l
  obtain ⟨G, hb, hNeA, h0⟩ := h l
  refine ⟨G, hb, ?_, ?_⟩
  · rw [algebraMapEqMvPoly_8]
    exact fun h' => hNeA ((MvPolynomial.map_injective _ (algebraMap K Ω).injective)
      (by simpa using h'))
  · have : (Sum.elim (algebraMap K Ω ∘ y) fun o : Option κ => o.elim ((algebraMap K Ω ∘ ξ) l)
        (algebraMap K Ω ∘ t)) = algebraMap K Ω ∘ Sum.elim y fun o : Option κ => o.elim (ξ l) t := by
      funext x
      rcases x with x | _ | x <;> rfl
    rw [this, MvPolynomial.aeval_algebraMap_apply, h0, map_zero]
/-- 选取 S 使 S.card ≤ logAux_15 r a。 -/ private theorem derivationLeLog (hsatAux : CharZeroIsAlgClosedCond_21) (hlift : SpaceAt.CharZeroDerivationCond_2)
    {K γ ι : Type} [Field K] [CharZero K] [Fintype ι] (r a : ℕ) (y : γ → K) (ξ : ι → K)
    (I : Fin r → ι) (v : Fin r → Derivation ℚ K K) (hι : card ι ≤ a) (hy : ∀ i k, v i (y k) = 0)
    (hjacImpl : matrixDet_2 v (ξ ∘ I) ≠ 0) (halg : MvPolyBddDegreeCond_4 a y (ξ ∘ I) ξ) :
    ∃ (S : Finset (MvPolynomial γ ℤ))
      (v' : Fin r → Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K)),
      S.card ≤ logAux_15 r a ∧ (∀ s ∈ S, BddDegA (logAux_15 r a) s) ∧
      (∀ i g, v' i (algebraMap K (AlgebraicClosure K) g) =
        algebraMap K (AlgebraicClosure K) (derivationAux_70 v (ξ ∘ I) i g)) ∧
      ∀ (O : ValuationSubring (AlgebraicClosure K)) (𝒲 : ValSubringNeZeroUnitGermData O (logAux_15 r a))
        (D : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K)),
        (∀ P, BddDegA (logAux_15 r a) P →
          MvPolynomial.aeval (Sum.elim (algebraMap K (AlgebraicClosure K) ∘ y)
            (algebraMap K (AlgebraicClosure K) ∘ ξ ∘ I)) P = 0 ∨
          MvPolynomial.aeval (Sum.elim (algebraMap K (AlgebraicClosure K) ∘ y)
            (algebraMap K (AlgebraicClosure K) ∘ ξ ∘ I)) P ∈ 𝒲.H) →
        (∀ s ∈ S, 𝒲.SuccH D (MvPolynomial.aeval (algebraMap K (AlgebraicClosure K) ∘ y) s)) →
        ∃ c : Fin r → AlgebraicClosure K, ∀ l,
          𝒲.SuccH (D + ∑ i, c i • v' i) (algebraMap K (AlgebraicClosure K) (ξ l)) := by
  choose v' hv' using fun i => hlift K (derivationAux_70 v (ξ ∘ I) i)
  have hSpanGtWithLp : ∀ i k, v' i ((algebraMap K (AlgebraicClosure K) ∘ ξ ∘ I) k) = 0 ↔ i ≠ k := by
    intro i k
    simp only [Function.comp_apply, hv']
    have := derivationEq_115 v (ξ ∘ I) hjacImpl i k
    simp only [Function.comp_apply] at this
    rw [this]
    have hk := valueNeZero_468 v (ξ ∘ I) hjacImpl k
    simp only [Function.comp_apply] at hk
    split_ifs with h <;> simp [h, hk]
  have hkill : ∀ i k, v' i ((algebraMap K (AlgebraicClosure K) ∘ y) k) = 0 := by
    intro i k
    simp only [Function.comp_apply, hv', derivationEqZero_13 v (ξ ∘ I) (y k) (fun b => hy b k),
      map_zero]
  obtain ⟨S, hcard, hb, hS⟩ := hsatAux (AlgebraicClosure K) γ ι r a
    (algebraMap K (AlgebraicClosure K) ∘ y) (algebraMap K (AlgebraicClosure K) ∘ ξ ∘ I)
    (algebraMap K (AlgebraicClosure K) ∘ ξ) v' hι hSpanGtWithLp hkill
    (algebraMapAux_27 a y (ξ ∘ I) ξ halg)
  exact ⟨S, v', hcard, hb, hv', fun O 𝒲 D h1 h2 => hS O 𝒲 D h1 h2⟩
/-- 估计有限和的上界。 -/ private theorem supportBound {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ e ∈ (P + Q).support, ((P + Q).coeff e).natAbs ≤
      ∑ e ∈ P.support, (P.coeff e).natAbs + ∑ e ∈ Q.support, (Q.coeff e).natAbs := by
  classical
  calc ∑ e ∈ (P + Q).support, ((P + Q).coeff e).natAbs
      ≤ ∑ e ∈ P.support ∪ Q.support, ((P + Q).coeff e).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ ∑ e ∈ P.support ∪ Q.support, ((P.coeff e).natAbs + (Q.coeff e).natAbs) :=
        Finset.sum_le_sum fun e _ => by
          have : (P + Q).coeff e = P.coeff e + Q.coeff e := by simp
          rw [this]
          exact Int.natAbs_add_le _ _
    _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun e _ he => by
            rw [MvPolynomial.notMem_support_iff.mp he]; rfl).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun e _ he => by
            rw [MvPolynomial.notMem_support_iff.mp he]; rfl).symm
/-- 证明总次数与系数绝对值之和的界。 -/ private theorem boundedDegreeMvPoly_91 {σ : Type} (g : ℕ) (hg : 1 ≤ g) (k : σ) (m : ℤ)
    (hm : m.natAbs ≤ 1) :
    BddDegA g (MvPolynomial.X k + MvPolynomial.C m) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_add _ _).trans ?_, (supportBound _ _).trans ?_⟩
  · rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
    simpa using hg
  · have h1 : ∑ e ∈ (MvPolynomial.X k : MvPolynomial σ ℤ).support,
        ((MvPolynomial.X k : MvPolynomial σ ℤ).coeff e).natAbs = 1 := by
      simp [MvPolynomial.support_X, MvPolynomial.coeff_X]
    have h2 : ∑ e ∈ (MvPolynomial.C m : MvPolynomial σ ℤ).support,
        ((MvPolynomial.C m : MvPolynomial σ ℤ).coeff e).natAbs ≤ 1 := by
      rcases eq_or_ne m 0 with h | h
      · simp [h]
      · rw [MvPolynomial.support_C, ite_eq_right_of_eq_false _ _ (eq_false h), Finset.sum_singleton,
          MvPolynomial.coeff_zero_C]
        exact hm
    have h3 : 2 ≤ 2 ^ g := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
    omega
/-- 证明 z.val (f + m) = z.val f + m。 -/ private theorem zModEqAdd_6 {K F : Type} [Field K] [Field F] (z : PtA K F) {f : K}
    (hf : f ∈ z.A) (m : ℤ) : z.val (f + m) = z.val f + m := by
  have hfm : f + m ∈ z.A := add_mem hf (intCast_mem z.A m)
  unfold PtA.val
  rw [dite_eq_left hfm, dite_eq_left hf]
  have : (⟨f + m, hfm⟩ : z.A) = ⟨f, hf⟩ + (m : z.A) := by ext; simp
  rw [this, map_add, map_intCast]
/-- 证明多项式的次数及系数界。 -/ private theorem totalDegreeEqDerivation {σ : Type} {g b X : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA g P)
    (hgb : g ≤ b) (hX : 2 ≤ X) : Arithmetic.submoduleMatrix.NumberFieldSide.MatDer X b P := by
  refine ⟨hP.1.trans hgb, ?_⟩
  calc Arithmetic.submoduleMatrix.NumberFieldSide.supportCoeff P ≤ 2 ^ g := hP.2
    _ ≤ X ^ g := Nat.pow_le_pow_left hX g
    _ ≤ X ^ b := Nat.pow_le_pow_right (by omega) hgb
/-- 选取 N 等，使所列约束同时成立。 -/ private theorem mvPolyEq_468 {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) (hreg : CharZeroGermCond)
    {γ β : Type} [Fintype γ] [Finite β] (a' X L g : ℕ) (y : γ → 𝒢.K)
    (u : β → Derivation ℚ 𝒢.K 𝒢.K) (S : Finset (MvPolynomial γ ℤ)) (hg : 1 ≤ g) (hGLeSize : g ≤ size L)
    (hCardLeG_3 : card γ ≤ g) (hCardLePow_3 : card γ ≤ 2 ^ a') (hs : 𝒢.s ≤ a') (ha : a' ≤ L) (hX : 2 ≤ X)
    (hS : S.card ≤ g) (hSb : ∀ s ∈ S, BddDegA g s)
    (hy : ∀ k, 𝒢.CoeffEvalH X L (y k) ∧ ∃ c : ℚ, 𝒢.z.val (y k) = c)
    (hvalAux : ∀ s ∈ S, MvPolynomial.aeval y s ≠ 0 → 𝒢.z.val (MvPolynomial.aeval y s) ≠ 0)
    (hli : LinearIndependent F (𝒢.mvPIffEval u y).row) :
    ∃ (N : ℕ) (τ : Fin N → MvPolynomial γ ℤ), (∀ l, BddDegA g (τ l)) ∧
      𝒢.NormalizedUnitProximity (2 * g) X (L + dimA a' 1) (fun l => MvPolynomial.aeval y (τ l)) ∧
      LinearIndependent F (𝒢.mvPIffEval u fun l => MvPolynomial.aeval y (τ l)).row ∧
      (∀ s ∈ S, MvPolynomial.aeval y s ≠ 0 → ∃ l, τ l = s) ∧
      ∀ k, ∃ l, ∃ m : ℤ, MvPolynomial.aeval y (τ l) = y k + m := by
  classical
  let m : γ → ℤ := fun k => if 𝒢.z.val (y k) = 0 then 1 else 0
  let T : Finset (MvPolynomial γ ℤ) := S.filter (fun s => MvPolynomial.aeval y s ≠ 0) ∪
    Finset.univ.image fun k => MvPolynomial.X k + MvPolynomial.C (m k)
  have hshift : ∀ k, MvPolynomial.X k + MvPolynomial.C (m k) ∈ T := fun k =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hT : ∀ P ∈ T, BddDegA g P ∧ 𝒢.z.val (MvPolynomial.aeval y P) ≠ 0 := by
    intro P hP
    rcases Finset.mem_union.mp hP with h | h
    · obtain ⟨err14, hNeA⟩ := Finset.mem_filter.mp h
      exact ⟨hSb P err14, hvalAux P err14 hNeA⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
      refine ⟨boundedDegreeMvPoly_91 g hg k (m k) (by simp only [m]; split_ifs <;> simp), ?_⟩
      rw [show MvPolynomial.aeval y (MvPolynomial.X k + MvPolynomial.C (m k)) = y k + (m k : 𝒢.K) by
        simp, zModEqAdd_6 𝒢.z (hy k).1.1 (m k)]
      simp only [m]
      split_ifs with h0
      · simp [h0]
      · simpa using h0
  have hmem : ∀ l, (T.equivFin.symm l : MvPolynomial γ ℤ) ∈ T := fun l => (T.equivFin.symm l).2
  refine ⟨T.card, fun l => (T.equivFin.symm l : MvPolynomial γ ℤ), fun l => (hT _ (hmem l)).1,
    ⟨?_, fun l => ⟨?_, (hT _ (hmem l)).2⟩⟩, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin, two_mul]
    refine (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_filter_le _ _).trans hS)
      (Finset.card_image_le.trans ?_))
    simpa using hCardLeG_3
  · exact (hreg F 𝒢 a' X L).2.2.2.1 γ y _ hs ha hX hCardLePow_3 (fun k => (hy k).1)
      (totalDegreeEqDerivation (hT _ (hmem l)).1 hGLeSize hX)
  · cases nonempty_fintype β
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine (Fintype.linearIndependent_iff.mp hli) c ?_
    funext k
    have h := congrFun hc (T.equivFin ⟨_, hshift k⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h ⊢
    simpa [Germ.mvPIffEval, Matrix.row, map_intCast] using h
  · intro s hs hNeA
    exact ⟨T.equivFin ⟨s, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, hNeA⟩)⟩, by simp⟩
  · intro k
    exact ⟨T.equivFin ⟨_, hshift k⟩, m k, by simp⟩
/-- 证明多项式的次数及系数界。 -/ private theorem matDerMonoInDegree {σ : Type} {X b b' : ℕ} {P : MvPolynomial σ ℤ}
    (h : Arithmetic.submoduleMatrix.NumberFieldSide.MatDer X b P) (hb : b ≤ b') (hX : 1 ≤ X) : Arithmetic.submoduleMatrix.NumberFieldSide.MatDer X b' P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right hX hb)⟩
/-- 证明 size L ≤ size L'。 -/ private theorem doubleExponentialMonotone {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)
/-- 证明 L ≤ size L。 -/ private theorem leDoubleExponential (L : ℕ) : L ≤ size L :=
  ((Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) Nat.lt_two_pow_self)).le
/-- 证明 dimA a 1 + dimA a 0 ≤ dimA a 6。 -/ private theorem dimBound_43 (a : ℕ) : dimA a 1 + dimA a 0 ≤ dimA a 6 := by
  unfold dimA
  have hx : 2 ≤ 1000 * (a + 1) := by omega
  generalize 1000 * (a + 1) = x at hx ⊢
  have h5 : 2 ≤ x ^ 5 := hx.trans (Nat.le_self_pow (by norm_num) _)
  calc x ^ 1 + x ^ 0 = x + 1 := by rw [pow_one, pow_zero]
    _ ≤ x * 2 := by omega
    _ ≤ x * x ^ 5 := Nat.mul_le_mul_left _ h5
    _ = x ^ 6 := by ring
/-- 证明条件 𝒢.MidMask a X (L + dimA a 1) 0。 -/ private theorem dimAux_17 {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ} (h : 𝒢.MidMask a X L 6) :
    𝒢.MidMask a X (L + dimA a 1) 0 := by
  refine ⟨h.1, h.2.1.trans (Nat.le_add_right _ _), h.2.2.1, fun H hH finsuppSingle_53 => h.2.2.2 H hH ?_⟩
  refine matDerMonoInDegree finsuppSingle_53 (doubleExponentialMonotone ?_) (by have := h.2.2.1; omega)
  have := dimBound_43 a
  omega
/-- 证明 a ≤ logAux_15 r a。 -/ private theorem leLogarithmicEnvelope (r a : ℕ) : a ≤ logAux_15 r a := by
  unfold logAux_15
  refine (Nat.lt_pow_succ_log_self (by norm_num) a).le.trans (Nat.pow_le_pow_right two_pos ?_)
  exact (by omega : Nat.log 2 a + 1 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))
/-- 证明条件 𝒲.SuccH D' x。 -/ private theorem unfoldAux_26 {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {n : ℕ}
    (𝒲 : ValSubringNeZeroUnitGermData O n) {D D' : Derivation ℚ Ω Ω} {x : Ω} (h : D x = D' x) (hD : 𝒲.SuccH D x) :
    𝒲.SuccH D' x := by
  unfold ValSubringNeZeroUnitGermData.SuccH at hD ⊢
  rwa [← h]
/-- 将左端的代入值写成右端的结构映射的取值。 -/ private theorem mvPolyEqAlgebraMap_31 {K σ : Type} [Field K] (x : σ → K) (P : MvPolynomial σ ℤ) :
    MvPolynomial.aeval (algebraMap K (AlgebraicClosure K) ∘ x) P =
      algebraMap K (AlgebraicClosure K) (MvPolynomial.aeval x P) :=
  MvPolynomial.aeval_algebraMap_apply _ _ _
/-- 证明条件 GermCond_6。 -/ theorem hliftLog : GermCond_6 := by
  intro hlift hreg _ _ hsatAux F _ _ 𝒢 a a' X L r ι γ β _ _ _ ξ y I v u hsetAux
  obtain ⟨hsq, -, pNat_3, hξ, -, hγ, hy, -, hvy, hjacImpl, hli, halg⟩ := hsetAux
  have hagImpl : a ≤ logAux_15 r a := leLogarithmicEnvelope r a
  have hg1 : 1 ≤ logAux_15 r a := Nat.one_le_two_pow
  have hgg : logAux_15 r a ≤ a' := (Nat.le_self_pow two_ne_zero _).trans hsq
  have hSizeDimEq := dimAux_17 𝒢 pNat_3
  obtain ⟨hs, hALeL, hX, -⟩ := pNat_3
  have hGLeSize : logAux_15 r a ≤ size L := hgg.trans (hALeL.trans (leDoubleExponential L))
  have hCardLePow_3 : card γ ≤ 2 ^ a' := (hγ.trans (hagImpl.trans hgg)).trans Nat.lt_two_pow_self.le
  obtain ⟨S, v₀, hS, hSb, hv₀, hHelim_2⟩ :=
    derivationLeLog hsatAux hlift r a y ξ I v hξ.1 hvy hjacImpl halg
  have hvalAux : ∀ s ∈ S, MvPolynomial.aeval y s ≠ 0 → 𝒢.z.val (MvPolynomial.aeval y s) ≠ 0 := by
    intro s hs' hNeA
    have hDimEq_14 : 𝒢.CoeffEvalH X (L + dimA a' 1) (MvPolynomial.aeval y s) :=
      (hreg F 𝒢 a' X L).2.2.2.1 γ y s hs hALeL hX hCardLePow_3 (fun k => (hy k).1)
        (totalDegreeEqDerivation (hSb s hs') hGLeSize hX)
    exact ((hreg F 𝒢 a' X (L + dimA a' 1)).2.2.2.2.1 _ hSizeDimEq hDimEq_14).1 hNeA
  obtain ⟨N, τ, hInjectiveEqRingHom, hunits, linearIndependentAux_54, hSumMemUse, -⟩ := mvPolyEq_468 𝒢 hreg a' X L (logAux_15 r a) y u S
    hg1 hGLeSize (hγ.trans hagImpl) hCardLePow_3 hs hALeL hX hS hSb hy hvalAux hli
  refine ⟨N, τ, hInjectiveEqRingHom, hunits, linearIndependentAux_54, ?_⟩
  intro v' hv' O 𝒲 D hH valuationAlgebraMap_5
  have helim : (Sum.elim (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) ∘ y)
      (algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) ∘ ξ ∘ I)) =
      algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) ∘ Sum.elim y (ξ ∘ I) := by
    funext x
    rcases x with x | x <;> rfl
  obtain ⟨c, hc⟩ := hHelim_2 O 𝒲 D (fun P hP => by rw [helim, mvPolyEqAlgebraMap_31]; exact hH P hP)
    (fun s hs' => by
      rw [mvPolyEqAlgebraMap_31]
      by_cases h0 : MvPolynomial.aeval y s = 0
      · left
        rw [h0, map_zero]
      · obtain ⟨l, hl⟩ := hSumMemUse s hs' h0
        rw [← hl]
        exact valuationAlgebraMap_5 l)
  refine ⟨fun b => ∑ i, c i * algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) ((matrixAux_224 v (ξ ∘ I))⁻¹ i b),
    fun l => unfoldAux_26 𝒲 ?_ (hc l)⟩
  simp only [Derivation.add_apply, finset_sum_derivation_apply, Derivation.smul_apply, smul_eq_mul, hv₀,
    hv', derivationAux_70, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  ring
end Arithmetic.V.SharpForm
end
end

/- P.M75747 -/
section
namespace Arithmetic.V.SharpForm
/-- 证明条件 GermCond_11。 -/ theorem germCond_3 : GermCond_11 := by
  intro hS hZImpl hP F _ _ 𝒢 a a' X L r ι γ β _ _ _ ξ y I v u h1 h2 h3 h4 h5 h6Aux h7 h8Aux h9Aux h10Aux h11Aux h12
  have hs : 𝒢.LogCardCond_6 a a' X L r ξ y I v u := ⟨h1, h2, h3, h4, h5, h6Aux, h7, h8Aux, h9Aux, h10Aux, h11Aux, h12⟩
  obtain ⟨N, τ, hb, hu, hl, hsatAux⟩ := hS F 𝒢 a a' X L r ι γ β ξ y I v u hs
  refine ⟨N, τ, hb, hu, hl, fun w C => ?_⟩
  have hz := hZImpl F 𝒢 a a' X L r N ι γ β ξ y I v u τ hs hb hu hl hsatAux w C
  have hp := hP F 𝒢 a a' X L r N ι γ β ξ y I v u τ hs hb hu hl hsatAux w C
  exact ⟨hz.1, fun q hq hn hw hwq => ⟨hz.2 q hq hn hw hwq, hp q hq hn hw hwq⟩⟩
end Arithmetic.V.SharpForm
end

/- P.M99443 -/
section
namespace Arithmetic.V.SharpForm
/-- 证明条件 ArithCond_128。 -/ theorem hfindHbasisHbasisUnfold : ArithCond_128 := fun hC hB hR hL hD hI logHeightAux_20 hW =>
  germCond_3 (hliftLog hC hR hL hD logHeightAux_20) (hfindHbasis hC hB hR hL hD hI hW)
    (hbasisUnfold hC hB hR hL hD hW)
end Arithmetic.V.SharpForm
end

/- P.M47429 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Module Matrix Height Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer)
open AbcStatement (tower)
open Fintype (card)
/-- 以 Real.log |(discr F : ℝ)| + c 作为左端的上界。 -/ def InfinitePlaceFinitePlaceCond_2 {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (x : ι → F) (V : σ → ι → F) (c : ℝ) :
    Prop := ∀ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι), (∀ w, matrixDet_3 x V (a w) ≠ 0) →
  (∀ w, matrixDet_3 x V (b w) ≠ 0) → infinitePlaceMult (matrixDet_3 x V) (fun I s => x (I s)) a b ≤ Real.log |(discr F : ℝ)| + c
/-- 规定 card σ + finrank ℚ F ≤ a 等条件。 -/ def CardFinrankCond (a β : ℕ) {F σ : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] {r : ℕ}
    (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) (V : σ → σ ⊕ Fin r → F) : Prop :=
  card σ + finrank ℚ F ≤ a ∧ r ≤ 2 ^ β ∧ (∀ l, BddDegA (2 ^ β) (R l)) ∧ (∀ l, x l ≠ 0) ∧ Tangent (dualNum3 R) x V
/-- 取值为 (minpoly ℚ (x (.inl k.1))).coeff k.2。 -/ def minpolyInl {F σ ν : Type} [Field F] [NumberField F] (x : σ ⊕ ν → F) (k : σ × Fin (finrank ℚ F)) : ℚ :=
  (minpoly ℚ (x (.inl k.1))).coeff k.2
/-- 取值为 2 ^ ((a + 11) ^ 163 * (β + 1))。 -/ def arithmeticAux_35 (a β : ℕ) : ℕ := 2 ^ ((a + 11) ^ 163 * (β + 1))
/-- 取值为 logAux_15 0 (arithmeticAux_35 a β) ^ 4。 -/ def arithmeticExplicitInequalities_2 (a β : ℕ) : ℕ := logAux_15 0 (arithmeticAux_35 a β) ^ 4
/-- 用幂定义 depth。 -/ def depth (a β : ℕ) : ℕ := dimA (arithmeticExplicitInequalities_2 a β) 9 * finInf (a ^ 2 + 1) (arithmeticExplicitInequalities_2 a β)
/-- 用幂定义 depthAux_12。 -/ def depthAux_12 (a β : ℕ) : ℕ := depth a β ^ (2 * a ^ 2 + 2) * arithmeticExplicitInequalities_2 a β
/-- 限制 logHeight₁ (aeval y P) 的上界。 -/ def MvPolyBddDegreeCond_11 : Prop := ∀ (γ : Type) [Fintype γ] (g : ℕ) (P : MvPolynomial γ ℤ) (y : γ → ℚ), BddDegA g P →
  logHeight₁ (aeval y P) ≤ g * (1 + ∑ k, logHeight₁ (y k))
/-- 规定条件 𝒢'.MidMask a X L k。 -/ def CharZeroGermCond_6 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ ℚ) (𝒢' : Germ F) (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (a X L k : ℕ),
  Function.Surjective ε.e → 𝒢.MidMask a X L k → 𝒢'.MidMask a X L k
/-- 要求存在 𝒢' 等，使所列约束同时成立。 -/ def NumFieldMvPolyCond_134 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β a' X L r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V (𝒢 : Germ ℚ) (c : σ × Fin (finrank ℚ F) → 𝒢.K),
  CardFinrankCond a β R x V → arithmeticAux_35 a β ≤ a' → 𝒢.s ≤ a' → a' ≤ L → 2 ≤ X →
  (∀ k, 𝒢.CoeffEvalH X L (c k) ∧ 𝒢.z.val (c k) = minpolyInl x k) →
    ∃ (𝒢' : Germ F) (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (ξ : σ ⊕ Fin r → 𝒢'.K), Function.Surjective ε.e ∧
      𝒢'.NormalizedUnitProximity (arithmeticAux_35 a β) X (L + dimA a' 1) ξ ∧ 𝒢'.z.val ∘ ξ = x ∧ (∀ l, aeval ξ (dualNum3 R l) = 0) ∧
        MvPolyBddDegreeCond_4 (arithmeticAux_35 a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ
/-- 要求存在 N 使 0 < N。 -/ def NumFieldGermCond_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (ι μ β : Type) [Fintype μ] [Fintype β]
  (n M s : ℕ) (Λ : ℝ) (ξ : ι → 𝒢.K) (f : μ → 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (y : μ → ℚ) (U : Matrix β μ ℚ)
  (C : Matrix (Fin s) β ℚ), 2 ≤ M → 𝒢.AbsCast n M ξ f (Fin.elim0 : Fin 0 → _) u → (∀ l, y l ≠ 0 ∧ 𝒢.z.val (f l) = y l) →
  𝒢.mvPIffEval u f = U.map Rat.cast → (∀ w i, CoeffCond_6 w (Real.exp Λ) y ((C * U) i)) →
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ 4 * n ^ 2 * (finrank ℚ F + 2) * Real.log M ∧
      InfinitePlaceExpCond N (Λ + Real.log M + 1) (𝒢.z.val ∘ ξ) (C.map Rat.cast * 𝒢.mvPIffEval u ξ)
/-- 要求存在 s 等，使所列约束同时成立。 -/ def CharZeroGermCond_12 : Prop := ∀ (F σ ν : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (𝒢 : Germ F) (a X L : ℕ) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (ξ : σ ⊕ ν → 𝒢.K) (V : Matrix σ (σ ⊕ ν) F), 𝒢.MidMask a X L 3 →
  card σ ≤ a → (∀ l, 𝒢.CoeffEvalH X L (ξ l)) → (∀ i, aeval ξ (ρ i) = 0) → Tangent ρ (𝒢.z.val ∘ ξ) V →
    ∃ (s : ℕ) (e : Fin s ↪ σ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (A : Matrix (Fin s) (σ ⊕ ν) F)
      (N : Matrix (Fin 𝒢.s) (Fin s) F), AlgebraicIndependent ℚ (ξ ∘ .inl ∘ e) ∧ 𝒢.mvPIffEval 𝒢.D ξ = N * A ∧ N.rank = s ∧
      A = A.submatrix id .inl * V ∧ A.submatrix id (.inl ∘ e) = 1 ∧ ∀ i ∉ Set.range e,
        let c : Option (Fin s) → σ ⊕ ν := fun o => .inl (o.elim i e)
        let x := 𝒢.z.val ∘ ξ
        MatDer X (size (L + dimA a 2)) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
          ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0
/-- 要求存在 e 使 e.det ≠ 0。 -/ def NumFieldGermCond_5 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L r : ℕ) (J : ℝ)
  (𝒢 : Germ ℚ) (𝒢' : Germ F) (ε : 𝒢.EtaleCoordinatesCoordConstPrimesData 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (ξ : σ ⊕ Fin r → 𝒢'.K),
  card σ + finrank ℚ F ≤ a → 𝒢.DisjointSubgroupEquivCond (arithmeticExplicitInequalities_2 a β) X L (depth a β * L) J → (∀ k, 𝒢.T k ∈ Set.range c) →
  (∀ k, 𝒢.CoeffEvalH X L (c k) ∧ logHeight₁ (𝒢.z.val (c k)) ≤ 2 * J) → Function.Surjective ε.e →
  𝒢'.NormalizedUnitProximity (arithmeticAux_35 a β) X (L + dimA (arithmeticExplicitInequalities_2 a β) 1) ξ →
  MvPolyBddDegreeCond_4 (arithmeticAux_35 a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ →
    ∃ e : Matrix (Fin 𝒢'.s) (Fin 𝒢'.s) F, e.det ≠ 0 ∧ ∀ (s : ℕ) (I : Fin s → Fin 𝒢'.s), ∃ N : ℕ,
      0 < N ∧ Real.log N ≤ J / (2 ^ (β + 3) * a ^ 2) ∧
        InfinitePlaceExpCond N (J / (2 ^ (β + 1) * a ^ 2)) (𝒢'.z.val ∘ ξ) (e.submatrix I id * 𝒢'.mvPIffEval 𝒢'.D ξ)
/-- 规定 Exceptional 的适用条件。 -/ def NumFieldMvPolyCond_149 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β X L r : ℕ) (J : ℝ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V (𝒢 : Germ ℚ) (c : σ × Fin (finrank ℚ F) → 𝒢.K),
  CardFinrankCond a β R x V → 𝒢.DisjointSubgroupEquivCond (arithmeticExplicitInequalities_2 a β) X L (depth a β * L) J → (∀ k, 𝒢.T k ∈ Set.range c) →
  (∀ k, 𝒢.CoeffEvalH X L (c k) ∧ 𝒢.z.val (c k) = minpolyInl x k ∧ logHeight₁ (minpolyInl x k) ≤ 2 * J) →
    Exceptional (2 ^ size (depth a β * L)) (x ∘ .inl) ∨ InfinitePlaceFinitePlaceCond_2 x V (J / 2 ^ β)
/-- 规定 Exceptional 的适用条件。 -/ def NumFieldMvPolyCond_112 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V, CardFinrankCond a β R x V →
  (2 ^ size (depthAux_12 a β) : ℕ) ≤ ∑ i, logHeight₁ (x (.inl i)) →
    Exceptional (2 ^ size (depthAux_12 a β)) (x ∘ .inl) ∨ InfinitePlaceFinitePlaceCond_2 x V ((∑ i, logHeight₁ (x (.inl i))) / 2 ^ β)
/-- 规定 InfinitePlaceFinitePlaceCond_2 的适用条件。 -/ def NumFieldMvPolyCond_154 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V, CardFinrankCond a β R x V →
    InfinitePlaceFinitePlaceCond_2 x V (arithmeticAux_35 a β * (1 + ∑ i, logHeight₁ (x (.inl i))))
/-- 以 towerAux a β 作为左端的上界。 -/ def SizeDepthCond_2 : Prop := ∀ a β, arithmeticAux_35 a β * (1 + 2 ^ size (depthAux_12 a β)) ≤ towerAux a β
/-- 规定条件 NumFieldMvPolyCond_134。 -/ def OneCond : Prop := MonotoneCondCond → MvPolyBddDegreeCond → (∀ a, CharZeroMvPolyCond_4 a (arithmeticAux a)^[81]) → GermSizeCond → CharZeroGermCond_4 →
  NumFieldMvPolyCond_134
/-- 规定条件 NumFieldGermCond_10。 -/ def OneCond_2 : Prop := RationalAbc.mvMat.NumFieldFinitePlaceCond_4 → One.MatrixPrimeCond_2 → PrimesMatrixCond_2 → NumFieldGermCond_10
/-- 规定条件 CharZeroGermCond_12。 -/ def LangCondCond_2 : Prop := CharZeroGermCond → PrimeCharPCond_4 → InrInlCarrier → CharZeroGermCond_12
/-- 规定条件 NumFieldGermCond_5。 -/ def LangCondCond : Prop := CharZeroGermCond → GermSizeCond → LogFinInfCond → MvPolyBddDegreeCond_11 → CharZeroGermCond_6 → CharZeroGermCond_3 → GermFinInfCond →
  NumFieldGermCond_10 → NumFieldGermCond_5
/-- 规定条件 NumFieldMvPolyCond_149。 -/ def LangCond_17 : Prop := MvPolyBddDegreeCond → CharZeroGermCond → LogFinInfCond → CharZeroGermCond_6 → NumFieldMvPolyCond_134 → NumFieldGermCond_5 → CharZeroGermCond_12 → NumFieldMvPolyCond_6 →
  NumFieldMatrixCond_12 → NumFieldMvPolyCond_149
/-- 规定条件 NumFieldMvPolyCond_112。 -/ def LangCond_12 : Prop := EffectiveLogDerivatives.mvMat.NumFieldMinpolyCond → CharZeroGermCond → GermSizeCond → LogFinInfCond → EtaleCoordinatesCardCond → NumFieldMvPolyCond_149 →
  NumFieldMvPolyCond_112
/-- 规定条件 NumFieldMvPolyCond_154。 -/ def LangCond_10 : Prop := MonotoneCondCond → MvPolyBddDegreeCond → CharZeroH.NumFieldInfinitePlaceCond_2 → IntermediateFieldSubmodMatrixData NumFieldQuotOfSizeCond → IntermediateFieldSubmodMatrixData MvPolyCardCond_9 →
  IntermediateFieldSubmodMatrixData Lang.NumFieldPolyCond → NumFieldMvPolyCond_154
/-- 规定条件 SizeDepthCond_2。 -/ def TowerCondCond_3 : Prop := LogFinInfCond → SizeDepthCond_2
/-- 规定条件 TowerCond_5。 -/ def TowerCondCond_4 : Prop := NumFieldMvPolyCond_112 → NumFieldMvPolyCond_154 → SizeDepthCond_2 → TowerCond_5
end Arithmetic.V.SharpForm
end
end

/- P.M01826 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.OneCond
open MvPolynomial Arithmetic.V.EffectiveForm
variable {σ τ : Type} (d : ℕ)
/-- 用有限和定义 mvPolyAux_424。 -/ def mvPolyAux_424 (n : ℕ) (s : σ) (v : τ) : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ :=
  X (.inr v) ^ n + ∑ k ∈ Finset.univ.filter (fun k : Fin d => (k : ℕ) < n), X (.inl (s, k)) * X (.inr v) ^ (k : ℕ)
/-- 证明 (mvPolyAux_424 d n s v) 满足规模界 (2 * d + 1)。 -/ theorem boundedDegreeMvPoly_46 (hB : MvPolyBddDegreeCond) {n : ℕ} (hn : n ≤ d) (s : σ) (v : τ) :
    BddDegA (2 * d + 1) (mvPolyAux_424 d n s v) := by
  have mono : ∀ {g g' : ℕ} {P : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ}, g ≤ g' → BddDegA g P → BddDegA g' P :=
    fun h hP => (hB _ Unit _ _ _ 0).1 h hP
  have hX : ∀ i, BddDegA 1 (X i : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ) := (hB _ Unit 0 0 0 0).2.2.1
  have hpowA : ∀ {g : ℕ} {P : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ}, BddDegA g P → ∀ k, BddDegA (k * g) (P ^ k) :=
    fun hP => (hB _ Unit _ 0 _ 0).2.2.2.2.2.2.2.1 hP
  have hxv : ∀ k, BddDegA k (X (.inr v) ^ k : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ) := fun k => by
    simpa using hpowA (hX (.inr v)) k
  have htermA : ∀ k : Fin d, BddDegA d (X (.inl (s, k)) * X (.inr v) ^ (k : ℕ) : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ) :=
    fun k => mono (by omega) ((hB _ Unit 1 k _ _).2.2.2.2.2.2.1 (hX _) (hxv k))
  have hsum := ((hB ((σ × Fin d) ⊕ τ) (Fin d) d 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
    (Finset.univ.filter fun k : Fin d => (k : ℕ) < n) _ fun k _ => htermA k).1
  have hcard : (Finset.univ.filter fun k : Fin d => (k : ℕ) < n).card ≤ d :=
    (Finset.card_filter_le _ _).trans (by simp)
  have h1 : BddDegA (2 * d) (X (.inr v) ^ n : MvPolynomial ((σ × Fin d) ⊕ τ) ℤ) := mono (by omega) (hxv n)
  exact (hB _ Unit (2 * d) 0 _ _).2.2.2.2.2.1 h1 (mono (by omega) hsum)
/-- 证明 pderiv (.inr u) (mvPolyAux_424 d n s v) = 0。 -/ theorem pderivEqZero_17 (n : ℕ) (s : σ) {u v : τ} (h : u ≠ v) : pderiv (.inr u) (mvPolyAux_424 d n s v) = 0 := by
  classical
  simp [mvPolyAux_424, Derivation.leibniz_pow, Derivation.leibniz, pderiv_X, Ne.symm h]
/-- 化简左端为 ∑ i ∈ Finset.range n, g i。 -/ theorem rangeEq_42 {M : Type} [AddCommMonoid M] {n : ℕ} (hn : n ≤ d) (g : ℕ → M) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin d => (k : ℕ) < n), g k = ∑ i ∈ Finset.range n, g i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < n then g i else 0), ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega
variable {F : Type} [Field F] [NumberField F]
/-- 化简左端为 0。 -/ theorem aevalEqZero_56 (x : σ → F) (s : σ) (v : τ) (w : τ → F) (hw : w v = x s) :
    aeval (Sum.elim (fun k : σ × Fin (Module.finrank ℚ F) => algebraMap ℚ F ((minpoly ℚ (x k.1)).coeff k.2)) w)
      (mvPolyAux_424 (Module.finrank ℚ F) (minpoly ℚ (x s)).natDegree s v) = 0 := by
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) (x s))
  have hn := minpoly.natDegree_le (A := ℚ) (x s)
  have h0 := minpoly.aeval ℚ (x s)
  rw [hm.as_sum] at h0
  simp only [mvPolyAux_424, map_add, map_sum, map_mul, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, hw]
  rw [rangeEq_42 _ hn (fun k => algebraMap ℚ F ((minpoly ℚ (x s)).coeff k) * x s ^ k)]
  simpa [Polynomial.aeval_def, Polynomial.eval₂_finsetSum] using h0
/-- 证明左端非零。 -/ theorem aevalNeZero_37 (x : σ → F) (s : σ) (v : τ) (w : τ → F) (hw : w v = x s) :
    aeval (Sum.elim (fun k : σ × Fin (Module.finrank ℚ F) => algebraMap ℚ F ((minpoly ℚ (x k.1)).coeff k.2)) w)
      (pderiv (.inr v) (mvPolyAux_424 (Module.finrank ℚ F) (minpoly ℚ (x s)).natDegree s v)) ≠ 0 := by
  classical
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) (x s))
  have hn := minpoly.natDegree_le (A := ℚ) (x s)
  have hsep := (Algebra.IsSeparable.isSeparable ℚ (x s)).aeval_derivative_ne_zero (minpoly.aeval ℚ (x s))
  rw [hm.as_sum] at hsep
  simp only [mvPolyAux_424, map_add, map_sum, Derivation.leibniz_pow, Derivation.leibniz, pderiv_X, Pi.single_apply]
  simp [hw]
  rw [rangeEq_42 _ hn (fun k => ((minpoly ℚ (x s)).coeff k : F) * ((k : F) * x s ^ (k - 1)))]
  simp [Polynomial.derivative_X_pow] at hsep
  convert hsep using 3
end Arithmetic.V.SharpForm.OneCond
end
end

/- P.M14757 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
namespace CharZeroGermCond_6
/-- 证明多项式的次数及系数界。 -/ theorem submodMatrixRename {σ τ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (h : MatDer X b P) {f : σ → τ}
    (hf : Function.Injective f) : MatDer X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  have : supportCoeff (rename f P) = supportCoeff P := by
    unfold supportCoeff
    rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ hxy => Finsupp.mapDomain_injective hf hxy]
    exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]
  exact this ▸ h.2
end CharZeroGermCond_6
/-- 证明条件 CharZeroGermCond_6。 -/ theorem equivOfBijective_5 : CharZeroGermCond_6 := by
  intro F _ _ 𝒢 𝒢' ε a X L k he h
  classical
  let σ : Fin 𝒢.s ≃ Fin 𝒢'.s := Equiv.ofBijective ε.e ⟨ε.e.injective, he⟩
  have hs : 𝒢'.s = 𝒢.s := by simpa using (Fintype.card_congr σ).symm
  have hvalAux : ∀ i, 𝒢'.z.val (𝒢'.T (σ i)) = algebraMap ℚ F (𝒢.z.val (𝒢.T i)) := fun i => by
    change 𝒢'.z.val (𝒢'.T (ε.e i)) = _
    rw [ε.coord]
    exact (ε.val _ (𝒢.mem i)).2
  have hcomp : 𝒢'.z.val ∘ 𝒢'.T = algebraMap ℚ F ∘ ((𝒢.z.val ∘ 𝒢.T) ∘ σ.symm) := by
    funext i'
    obtain ⟨i, rfl⟩ := σ.surjective i'
    simp [hvalAux]
  refine ⟨hs ▸ h.1, h.2.1, h.2.2.1, fun H hH hsmImpl h0 => ?_⟩
  have hHAux : rename σ.symm H ≠ 0 := fun h' =>
    hH (rename_injective _ σ.symm.injective (by rw [h', map_zero]))
  refine h.2.2.2 _ hHAux (CharZeroGermCond_6.submodMatrixRename hsmImpl σ.symm.injective) ?_
  apply (algebraMap ℚ F).injective
  rw [map_zero, aeval_rename, ← h0, hcomp]
  exact MvPolynomial.comp_aeval_apply _ (algebraMap ℚ F).toIntAlgHom H
end Arithmetic.V.SharpForm
end
end

/- P.M15226 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
/-- 证明条件 GermCondCond_3。 -/ theorem basisAux_3 : GermCondCond_3 := by
  intro hS F _ 𝒢 a X L ι _ y P hs ha hX hι hy hP
  exact ⟨(mvPolyEq_3 𝒢.z y (fun l => (hy l).1) P).1,
    (hS a X L 𝒢.s 𝒢.K ι 𝒢.T y 𝒢.basis hs ha hX hι fun l => (hy l).2).1 P hP⟩
end Arithmetic.V.SharpForm
end
end

/- P.M14132 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
/-- 证明条件 GermCond_10。 -/ theorem germCond_2 : GermCond_10 := fun _ _ 𝒢 _ _ _ _ _ hX ec2 hL h =>
  𝒢.sizedAux_2 hX ec2 hL h
end Arithmetic.V.SharpForm
end
end

end
