import Conjectures.Goldbach.AlreadSumProduct.SharpInequalityAssembly2
import Conjectures.Goldbach.AlreadSumProduct.GermDepthBounds
import Conjectures.Goldbach.AlreadSumProduct.GrowthSteps2
import Conjectures.Goldbach.AlreadSumProduct.SizeArithmetic2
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

/-! 按导子个数下降，估计导数矩阵的行空间。研究正则参数化在代入和求导下的变化。 -/

/- P.M81906 -/
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial NumberField AbcStatement Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open TrivSqZeroExt
namespace NumFieldRelativeInequalityAt_5
/-- 给出 (eval₂ (Int.castRingHom _) y p).fst 的等价表达式。 -/ theorem evalEq_257 {κ : Type} (y : κ → TrivSqZeroExt ℚ ℚ) (p : MvPolynomial κ ℤ) :
    (eval₂ (Int.castRingHom _) y p).fst = eval₂ (Int.castRingHom ℚ) (fun k => (y k).fst) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp]
/-- 给出 (eval₂ (Int.castRingHom _) y p).snd 的等价表达式。 -/ theorem evalEq_284 {κ : Type} [Fintype κ] (y : κ → TrivSqZeroExt ℚ ℚ) (p : MvPolynomial κ ℤ) :
    (eval₂ (Int.castRingHom _) y p).snd =
      ∑ k, (y k).snd * eval₂ (Int.castRingHom ℚ) (fun k => (y k).fst) (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [eval₂_mul, eval₂_X, snd_mul, smul_eq_mul, op_smul_eq_mul, hp, evalEq_257, pderiv_mul,
      pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp only [eval₂_add, eval₂_mul, eval₂_X, apply_ite (eval₂ _ _), eval₂_zero, mul_add, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring
/-- 给出 (evalDerivation c t θ P).fst 的等价表达式。 -/ theorem evalDerivationEq_2 {γ ι : Type} (c : γ → TrivSqZeroExt ℚ ℚ) (t : ι → TrivSqZeroExt ℚ ℚ) (θ : TrivSqZeroExt ℚ ℚ)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (evalDerivation c t θ P).fst = evalDerivation (fun k => (c k).fst) (fun k => (t k).fst) θ.fst P :=
  FinsetProdPowSubTheory.elimEq (fstHom ℚ ℚ ℚ).toRingHom c t θ P
/-- 证明含和的等式。 -/ theorem sumEq_237 {κ : Type} (k : κ) (p q : Polynomial (MvPolynomial κ ℤ)) :
    ((p + q).sum fun n b => Polynomial.monomial n (pderiv k b)) =
      (p.sum fun n b => Polynomial.monomial n (pderiv k b)) + q.sum fun n b => Polynomial.monomial n (pderiv k b) :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)
/-- 化简左端为 Polynomial.monomial n (pderiv k a)。 -/ theorem polynomialEq_80 {κ : Type} (k : κ) (n : ℕ) (a : MvPolynomial κ ℤ) :
    ((Polynomial.monomial n a).sum fun n b => Polynomial.monomial n (pderiv k b)) =
      Polynomial.monomial n (pderiv k a) :=
  Polynomial.sum_monomial_index _ _ (by simp)
/-- 给出 (evalDerivation c t θ P).snd 的等价表达式。 -/ theorem evalDerivationEqElim {γ ι : Type} [Fintype γ] [Fintype ι] (c : γ → TrivSqZeroExt ℚ ℚ) (t : ι → TrivSqZeroExt ℚ ℚ)
    (θ : TrivSqZeroExt ℚ ℚ) (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (evalDerivation c t θ P).snd = ∑ k, (Sum.elim c t k).snd * evalDerivation (fun k => (c k).fst) (fun k => (t k).fst) θ.fst
      (P.sum fun n b => Polynomial.monomial n (pderiv k b)) +
      evalDerivation (fun k => (c k).fst) (fun k => (t k).fst) θ.fst (Polynomial.derivative P) * θ.snd := by
  have hfst : (fun k => (Sum.elim c t k).fst) = Sum.elim (fun k => (c k).fst) (fun k => (t k).fst) := by
    funext k; cases k <;> rfl
  have hA : ∀ a, (derivationAux_2 c t a).fst = derivationAux_2 (fun k => (c k).fst) (fun k => (t k).fst) a := fun a => by
    rw [derivationAux_2, coe_eval₂Hom, evalEq_257, hfst]; rfl
  have hB : ∀ a, (derivationAux_2 c t a).snd =
      ∑ k, (Sum.elim c t k).snd * derivationAux_2 (fun k => (c k).fst) (fun k => (t k).fst) (pderiv k a) := fun a => by
    rw [derivationAux_2, coe_eval₂Hom, evalEq_284, hfst]; rfl
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [evalDerivation, sumEq_237, Polynomial.eval₂_add, snd_add, Polynomial.derivative_add] at *
    rw [hp, hq]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  | monomial n a =>
    simp only [evalDerivation, polynomialEq_80, Polynomial.eval₂_monomial, snd_mul, fst_pow, snd_pow, smul_eq_mul, op_smul_eq_mul, hA, hB,
      Polynomial.derivative_monomial, map_mul, map_natCast, nsmul_eq_mul, Finset.sum_mul, Nat.pred_eq_sub_one]
    simp only [mul_assoc]
    ring
/-- 证明含结构映射的等式。 -/ theorem derivationEqAeval_6 {γ ι : Type} [Fintype γ] [Fintype ι] (c : γ → ℚ) (x u : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (derivationAux_2 (algebraMap ℚ (TrivSqZeroExt ℚ ℚ) ∘ c) (fun m => inl (x m) + inr (u m)) P).snd =
      ∑ m, u m * aeval x (pderiv m (subst c P)) := by
  have h : (fun k => (Sum.elim (algebraMap ℚ (TrivSqZeroExt ℚ ℚ) ∘ c) (fun m => inl (x m) + inr (u m)) k).fst) =
      Sum.elim c x := by
    funext k; cases k <;> simp [algebraMap_eq_inl]
  rw [derivationAux_2, coe_eval₂Hom, evalEq_284, h, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, algebraMap_eq_inl, snd_inl, zero_mul,
    Finset.sum_const_zero, zero_add, snd_add, snd_inr]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← FinsetProdPowSubTheory.pderivEq_5, ← FinsetProdPowSubTheory.derivationEqAeval_2]
  simp [derivationAux_2]
/-- 给出 aeval y (pderiv m (subst c P)) 的等价表达式。 -/ theorem aevalEq_44 {γ ι : Type} (c : γ → ℚ) (y : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) (m : ι) :
    aeval y (pderiv m (subst c P)) = derivationAux_2 c y (pderiv (.inr m) P) := by
  rw [← FinsetProdPowSubTheory.pderivEq_5, ← FinsetProdPowSubTheory.derivationEqAeval_2]
  rfl
end NumFieldRelativeInequalityAt_5
namespace InverseInverseMulCancelRightTheory
open NumFieldRelativeInequalityAt_5
/-- 证明条件 NumFieldRelativeInequalityAt_5。 -/ theorem hcoordInl_2 : NumFieldRelativeInequalityAt_5 := by
  intro σ _ _ r 𝓛 x V A γ _ 𝒮 c j ϑ hcj isInt181 hreg hcoord hyp i l
  classical
  set t : Fin 𝓛.s → ℚ := fun i => x (.inl (𝓛.e i))
  set z : γ ⊕ Fin 𝓛.s → ℚ := Sum.elim 0 (Pi.single i 1)
  obtain ⟨hPolyGtMap, hW', hNeA⟩ := hreg
  set δ := -(∑ k, z k * evalDerivation c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b))) /
    evalDerivation c t ϑ (Polynomial.derivative 𝒮.W)
  set explicitBounds_8 : Fin 𝓛.s → TrivSqZeroExt ℚ ℚ := fun k => inl (t k) + inr (Pi.single i 1 k)
  set θ : TrivSqZeroExt ℚ ℚ := inl ϑ + inr δ
  have e1 : (fun k => ((algebraMap ℚ (TrivSqZeroExt ℚ ℚ) ∘ c) k).fst) = c := by
    funext k; simp [algebraMap_eq_inl]
  have e2 : (fun k => (explicitBounds_8 k).fst) = t := by funext k; simp [explicitBounds_8]
  have e3A : θ.fst = ϑ := by simp [θ]
  have hfst : ∀ P, (evalDerivation (algebraMap ℚ _ ∘ c) explicitBounds_8 θ P).fst = evalDerivation c t ϑ P := fun P => by
    rw [evalDerivationEq_2, e1, e2, e3A]
  have hsnd : ∀ P, (evalDerivation (algebraMap ℚ _ ∘ c) explicitBounds_8 θ P).snd = 𝒮.val5 c t ϑ z P := fun P => by
    have e4 : ∀ k, (Sum.elim (algebraMap ℚ (TrivSqZeroExt ℚ ℚ) ∘ c) explicitBounds_8 k).snd = z k := by
      rintro (k | k)
      · simp [algebraMap_eq_inl, z]
      · simp only [Sum.elim_inr, explicitBounds_8, z, snd_add, snd_inl, snd_inr, zero_add]
    rw [evalDerivationEqElim, e1, e2, e3A]
    simp only [e4, FldZeroZero.val5, θ, snd_add, snd_inl, snd_inr, zero_add, δ]
    ring
  have hB0 : evalDerivation c t ϑ 𝒮.B ≠ 0 := fun h => hNeA l (by simp [FldZeroZero.coordVar, h])
  have hA0Aux : evalDerivation c t ϑ (𝒮.A l) ≠ 0 := fun h => hNeA l (by simp [FldZeroZero.coordVar, h])
  have hW : evalDerivation (algebraMap ℚ _ ∘ c) explicitBounds_8 θ 𝒮.W = 0 := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [hfst]; exact hPolyGtMap
    · rw [hsnd]; simp only [FldZeroZero.val5, snd_zero]; field_simp; ring
  have hBuImpl : IsUnit (evalDerivation (algebraMap ℚ _ ∘ c) explicitBounds_8 θ 𝒮.B) :=
    isUnit_iff_isUnit_fst.2 (by rw [hfst]; exact hB0.isUnit)
  obtain ⟨hEval6, transcendentalAlgebraMap_9⟩ := hyp _ explicitBounds_8 θ hW hBuImpl
  set Y : σ ⊕ Fin r → TrivSqZeroExt ℚ ℚ := fun m => evalDerivation (algebraMap ℚ _ ∘ c) explicitBounds_8 θ (𝒮.A m) *
    Ring.inverse (evalDerivation (algebraMap ℚ _ ∘ c) explicitBounds_8 θ 𝒮.B)
  have hSubmodDepMembership : ∀ m, Y m * evalDerivation (algebraMap ℚ _ ∘ c) explicitBounds_8 θ 𝒮.B = evalDerivation (algebraMap ℚ _ ∘ c) explicitBounds_8 θ (𝒮.A m) :=
    fun m => Ring.inverse_mul_cancel_right _ _ hBuImpl
  have hHahnSeriesEq : ∀ m, (Y m).fst = x m := fun m => by
    have h := congrArg TrivSqZeroExt.fst (hSubmodDepMembership m)
    rw [fst_mul, hfst, hfst] at h
    rw [eq_div_of_mul_eq hB0 h, ← hcoord]
    rfl
  set u : σ ⊕ Fin r → ℚ := fun m => (Y m).snd
  have hOneEq_12 : ∀ m, x m * 𝒮.val5 c t ϑ z 𝒮.B + u m * evalDerivation c t ϑ 𝒮.B = 𝒮.val5 c t ϑ z (𝒮.A m) := fun m => by
    have h := congrArg TrivSqZeroExt.snd (hSubmodDepMembership m)
    rw [snd_mul, smul_eq_mul, op_smul_eq_mul, hfst, hsnd, hsnd, hHahnSeriesEq] at h
    exact h
  have hYEqInl : Y = fun m => inl (x m) + inr (u m) :=
    funext fun m => TrivSqZeroExt.ext (by simp [hHahnSeriesEq]) (by simp [u])
  have hTuImpl : ∀ i' ∉ Finset.univ.map (vEqAlgIndependent 𝓛), ∑ m, u m * aeval x (pderiv m (subst 𝓛.c (matrixCard 𝓛 i'))) = 0 := by
    intro i' hi'
    have h := (hEval6 i').resolve_right fun ⟨a, ha⟩ => hi' (ha ▸ Finset.mem_map_of_mem _ (Finset.mem_univ a))
    change derivationAux_2 _ Y _ = 0 at h
    rw [hYEqInl] at h
    have h2 : derivationAux_2 (algebraMap ℚ (TrivSqZeroExt ℚ ℚ) ∘ 𝓛.c) (fun m => inl (x m) + inr (u m)) (matrixCard 𝓛 i') = 0 := by
      rw [← h]
      simp only [derivationAux_2, coe_eval₂Hom, eval₂_rename, Sum.elim_comp_map, ← hcj]
      rfl
    rw [← derivationEqAeval_6, h2, snd_zero]
  have sumCond_5 : ∀ i' ∉ Finset.univ.map (vEqAlgIndependent 𝓛), ∑ m, A i m * aeval x (pderiv m (subst 𝓛.c (matrixCard 𝓛 i'))) = 0 := by
    rintro (a | k) hi'
    · have ha : a ∉ Finset.univ.map 𝓛.e := fun h => hi' (by simpa [vEqAlgIndependent] using h)
      rw [show matrixCard 𝓛 (.inl a) = rename (Sum.map id Sum.inl) (𝓛.R a) from rfl,
        EtaleVarsRenameTheory.elimEq_9, Fintype.sum_sum_type]
      have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst 𝓛.c (𝓛.R a)) : MvPolynomial (σ ⊕ Fin r) ℚ) = 0 :=
        fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
          obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
          exact Sum.inl_ne_inr hb
      simp only [h0, map_zero, mul_zero, Finset.sum_const_zero, add_zero, pderiv_rename Sum.inl_injective,
        aeval_rename, aevalEq_44]
      rw [← (isInt181.cAux i).2 a ha]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp only [show matrixCard 𝓛 (.inr k) = 𝓛.ρ k from rfl, aevalEq_44]
      rw [← (isInt181.cAux i).1 k]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hE := (EtaleVarsRenameTheory.inlUniv σ r 𝓛 x V A isInt181).2 (u - A i) (fun m hm => by
      obtain ⟨i', -, rfl⟩ := Finset.mem_map.1 hm
      have h := transcendentalAlgebraMap_9 i'
      change Y _ = explicitBounds_8 i' at h
      simp only [Pi.sub_apply, u, h, explicitBounds_8, snd_add, snd_inl, snd_inr, zero_add]
      simp [vEqAlgIndependent, isInt181.existsSubmodSpan, Pi.single_apply, eq_comm])
    (fun i' hi' => by simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hTuImpl i' hi', sumCond_5 i' hi', sub_zero])
  have hul : u l = A i l := sub_eq_zero.1 (congrFun hE l)
  have hxl : x l = evalDerivation c t ϑ (𝒮.A l) / evalDerivation c t ϑ 𝒮.B := by rw [← hcoord]; rfl
  have h2 := hOneEq_12 l
  rw [← hul, hxl] at *
  simp only [FldZeroZero.valuationEq_9]
  field_simp at h2 ⊢
  linear_combination -h2
end InverseInverseMulCancelRightTheory
end Arithmetic.V.SubIffFam
end
end

/- P.M40949 -/
section
namespace Arithmetic.Variants.TowerComparisons.SubEqCases
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.V.SubIffFam.InverseInverseMulCancelRightTheory Arithmetic.V.SubIffFam.DegreeMapDomainDegreeDerivativeLtTheory
/-- 证明条件 MvPolyCardCond_29。 -/ theorem hstepCharZero (hn : ArithVariantsCond_9) (hs : MonotoneCondCond_11) : MvPolyCardCond_29 := by
  intro a G G' hstepA hq hinv γ σ K _ _ _ _ iA s r g 𝒮 ρ c T sumSubtypeAddSumSubtype t ϑ H ha htLeRk hH hc hT hW hminAux hreg E _ _ z t₀ germAux_16 h hz
    hr0 hs0
  have : CharZero K := algebraRat.charZero K
  have e : iA = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst e
  have hsq := powBoundAux_429 hstepA.1
  have hle : ∀ b, b ≤ G b := fun b => le_trans (by nlinarith) (hsq b)
  have h1 : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (hsq g)
  have h1Impl : (1:ℝ) ≤ G g := by exact_mod_cast h1
  rcases hs a G hstepA.1 (hn a G hstepA.1 hinv hq) γ σ s r (G g) 𝒮 ρ c t ϑ (G g * H) K T sumSubtypeAddSumSubtype ha htLeRk (by nlinarith) hc
    hreg hT hW hminAux E z t₀ germAux_16 h hz hr0 hs0 with ⟨P, h0, hd, hh, hvAux⟩ | h
  · left
    have a1 : G g ≤ G^[6] (G g) := Function.id_le_iterate_of_id_le (f := G) hle 6 (G g)
    have a2 : G^[6] (G g) * G g ≤ G (G^[6] (G g)) := le_trans (by nlinarith) (hsq _)
    have a3 : G (G^[6] (G g)) ≤ G' g := by
      refine le_trans (hle _) (le_trans (le_of_eq ?_) (hstepA.2 g))
      simp [Function.iterate_succ_apply']
    have a4A : ((G^[6] (G g) : ℕ) : ℝ) * G g ≤ G' g := by exact_mod_cast a2.trans a3
    refine ⟨P, h0, hd.trans (by nlinarith), fun α => (hh α).trans ?_, hvAux⟩
    have := abs_nonneg h
    have n : (0:ℝ) ≤ (G^[6] (G g) : ℕ) := Nat.cast_nonneg _
    have b1A : G g * H + |h| ≤ G g * (H + |h|) := by nlinarith
    calc _ ≤ ((G^[6] (G g) : ℕ) : ℝ) * (G g * (H + |h|)) := by gcongr
      _ = ((G^[6] (G g) : ℕ) : ℝ) * G g * (H + |h|) := by ring
      _ ≤ _ := by gcongr
  · exact Or.inr h
/-- 由 hstepHsize_4 推出 HeightTransferCond_2。 -/ theorem hstepHsizeInlUniv : HeightTransferCond_2 :=
  hstepHsize_4 EtaleVarsRenameTheory.inlUniv hcoordInl_2
    (hstepCharZero hquotAlgebraMap hnormHcard)
end Arithmetic.Variants.TowerComparisons.SubEqCases
end

/- P.M36350 -/
section
namespace Arithmetic.V.SubIffFam
/-- 由 placeMulEq 推出 DenCond_2。 -/ theorem arithmeticVariants_14 : DenCond_2 :=
  Arithmetic.Variants.TowerComparisons.SubEqCases.placeMulEq Arithmetic.Variants.TowerComparisons.SubEqCases.hWKey
    Arithmetic.Variants.TowerComparisons.SubEqCases.mvPolyAlgClosure Arithmetic.Variants.TowerComparisons.SubEqCases.dualIntermediateField_2
    Arithmetic.Variants.TowerComparisons.SubEqCases.mulEqFEq Arithmetic.Variants.TowerComparisons.SubEqCases.matrixIntermediateField
end Arithmetic.V.SubIffFam
end

/- P.M02820 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc
namespace DerivationCondSubmod
/-- 证明条件 ComputableFactorialCond x V U G'。 -/ lemma germAux_3 {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (h : G' ≤ G) (hg : ComputableFactorialCond x V U G) : ComputableFactorialCond x V U G' := by
  obtain ⟨o, hf, hG, ho⟩ := hg
  exact ⟨o, hf, h.trans hG, ho⟩
/-- 证明 dimA a k ≤ dimA b k。 -/ lemma dimBound_8 {a b : ℕ} (k : ℕ) (h : a ≤ b) : dimA a k ≤ dimA b k :=
  Nat.pow_le_pow_left (by omega) k
/-- 证明 J 非负。 -/ lemma lamNonneg_5 {𝒢 : Germ ℚ} {a X L L' : ℕ} {J : ℝ} (h : 𝒢.DisjointSubgroupEquivCond a X L L' J) : 0 ≤ J := by
  obtain ⟨-, -, -, hX, m, hm, -⟩ := h
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  exact le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hX1)) hm
/-- 证明条件 DisjointSubgroupEquivCond。 -/ lemma hLAux (updateAux_19 : CharZeroGermCond) {𝒢 : Germ ℚ} {a X L L' a₁ L₁ L₁' : ℕ} {J : ℝ}
    (h : 𝒢.DisjointSubgroupEquivCond a X L L' J) (hs : 𝒢.s ≤ a₁) (ha : a₁ ≤ L₁) (hL : 0 < L₁) (hL' : L₁' ≤ L') :
    𝒢.DisjointSubgroupEquivCond a₁ X L₁ L₁' J :=
  (((updateAux_19 ℚ 𝒢 a X L).2.2.2.2.2.2 L' J h).2 a₁ L₁ L₁' hs ha hL).1 hL'
/-- 证明条件 LinearIndependentRowCond。 -/ lemma hcardMono (updateAux_19 : CharZeroGermCond) {𝒢 : Germ ℚ} {a a₂ X L L₂ : ℕ} {J : ℝ} {ι β : Type} [Fintype ι]
    [Fintype β] {r : ℕ} {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K}
    (ha : a ≤ a₂) (hL : L ≤ L₂) (hX : 1 ≤ X) (hJA : 0 ≤ J) (h : 𝒢.LinearIndependentRowCond a X L J f v u) :
    𝒢.LinearIndependentRowCond a₂ X L₂ J f v u := by
  obtain ⟨⟨⟨hc, hf⟩, hsum⟩, hli, ⟨⟨hviImpl, hVrEqExp⟩, hcard⟩, hinv⟩ := h
  have mono : ∀ g, 𝒢.CoeffEvalH X L g → 𝒢.CoeffEvalH X L₂ g := fun g hg => (updateAux_19 ℚ 𝒢 a X L).1 X L₂ g hX le_rfl hL hg
  refine ⟨⟨⟨hc.trans ha, fun l => ⟨mono _ (hf l).1, (hf l).2⟩⟩, hsum.trans ?_⟩, hli,
    ⟨⟨hviImpl, fun b i => mono _ (hVrEqExp b i)⟩, hcard⟩, hinv⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hJA
/-- 证明条件 𝒢.GermCond_3 (Sum.elim f f') v u G。 -/ lemma elimAux_152 (matrixCond_92 : MatrixCond_19) {𝒢 : Germ ℚ} {ι β : Type} [Fintype β] [DecidableEq β] {r m : ℕ}
    (f : ι → 𝒢.K) (f' : Fin m → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) {G : ℝ}
    (h : 𝒢.GermCond_3 f v u G) : 𝒢.GermCond_3 (Sum.elim f f') v u G :=
  matrixCond_92.1 ι (ι ⊕ Fin m) (Fin r) (Fin r) β β (𝒢.z.val ∘ Sum.elim f f') Sum.inl (𝒢.mvPIffEval v f) (𝒢.mvPIffEval u f)
    (𝒢.mvPIffEval v (Sum.elim f f')) (𝒢.mvPIffEval u (Sum.elim f f')) 1 0 1 (Equiv.refl β) G G le_rfl
    (by rw [Matrix.one_mul]; rfl) (by rw [Matrix.zero_mul, zero_add, Matrix.one_mul]; rfl) (by simp) h
/-- 证明向量族的线性无关性。 -/ lemma linearIndependentElim_3 {𝒢 : Germ ℚ} {ι : Type} {m : ℕ} (f : ι → 𝒢.K) (f' : Fin m → 𝒢.K)
    (h : LinearIndependent ℚ (𝒢.mvPIffEval 𝒢.D f).row) : LinearIndependent ℚ (𝒢.mvPIffEval 𝒢.D (Sum.elim f f')).row :=
  LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ Sum.inl) h
/-- 估计 ((n : ℝ) + 2) ^ 2 * J / k 的上界。 -/ lemma powLeMin_3 {n r k : ℕ} {J : ℝ} (hr : r ≤ n) (hJA : 0 ≤ J) :
    ((n : ℝ) + 2) ^ 2 * J / k ≤
      (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * J / k + min (-(J / k)) (r * -(J / k)) - 2 * J / k := by
  have ht : 0 ≤ J / k := div_nonneg hJA (Nat.cast_nonneg k)
  have hr' : (r : ℝ) ≤ n := by exact_mod_cast hr
  have hminAux : -((r : ℝ) + 1) * (J / k) ≤ min (-(J / k)) (r * -(J / k)) :=
    le_min (by nlinarith [mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) ht]) (by nlinarith)
  rw [mul_div_assoc, mul_div_assoc, mul_div_assoc]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hr') ht, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) ht]
/-- 证明 2 * J / k ≤ ((n : ℝ) + 2) ^ 2 * J / k。 -/ lemma mulLePow_102 (n k : ℕ) {J : ℝ} (hJA : 0 ≤ J) : 2 * J / k ≤ ((n : ℝ) + 2) ^ 2 * J / k := by
  have ht : 0 ≤ J / k := div_nonneg hJA (Nat.cast_nonneg k)
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) ht
end DerivationCondSubmod
open DerivationCondSubmod in
/-- 证明条件 DerivationCondSubmod。 -/ theorem absurdNotLtZero : DerivationCondSubmod := by
  intro matrixCond_92 updateAux_19 skelAux_3 germAux_21 coreAux_101 germAux_22 n
  induction n with
  | zero => intro 𝒢 a k X L r J ι β _ _ _ f v u hr; exact absurd hr (Nat.not_lt_zero r)
  | succ n ih =>
  intro 𝒢 a k X L r J ι β _ _ _ f v u hr hk hka hTypeAux_9 hDerivationEqBy hQ
  have hrn : r ≤ n := Nat.lt_succ_iff.mp hr
  have hJA : 0 ≤ J := lamNonneg_5 hTypeAux_9
  have hs : 𝒢.s ≤ a := hTypeAux_9.1
  have hL0Aux : 0 < L := hTypeAux_9.2.2.1
  have hX : 1 ≤ X := by have := hTypeAux_9.2.2.2.1; omega
  set a' := up n a
  set b := up n a'
  set S := logAux_15 n b ^ 4
  have hLeRflEq_4 : a ≤ a' := (skelAux_3.1 n n a a le_rfl le_rfl).1
  have algebraMapAux_182 : a' ≤ b := (skelAux_3.1 n n a' a' le_rfl le_rfl).1
  have hLeRflEq_11 : up r a ≤ a' := (skelAux_3.1 r n a a hrn le_rfl).2.1
  have hLeRflEq_48 : up r a' ≤ b := (skelAux_3.1 r n a' a' hrn le_rfl).2.1
  have hbSAux : b ≤ S := (skelAux_3.1 n n b b le_rfl le_rfl).2.2.1.trans (Nat.le_self_pow (by norm_num) _)
  have hsym : logAux_15 r a' ^ 4 ≤ S :=
    Nat.pow_le_pow_left (skelAux_3.1 r n a' b hrn algebraMapAux_182).2.2.2.1 4
  have hmpos : 0 < finInf n b := (skelAux_3.1 n n b b le_rfl le_rfl).2.2.2.2.1
  have hGerm_2 : a' ≤ S := algebraMapAux_182.trans hbSAux
  set L₁ := S * L with hL₁
  set L₂ := L₁ + dimA a' 7 with hL₂
  have hLeMulOfPosRightEq_3 : S ≤ L₁ := Nat.le_mul_of_pos_right S hL0Aux
  have hLeAddRightEq_3 : S ≤ L₂ := hLeMulOfPosRightEq_3.trans (Nat.le_add_right _ _)
  have hValueNonneg_118 : 0 < L₁ := by omega
  have hLogEqLogNonneg_86 : 0 < L₂ := by omega
  set c := 1000 * (S + 1) with hc
  set Y := dimA S 13 * finInf n b with hY
  set A := dimA b 10 * finInf n b with hA
  have hmult : finInf (n + 1) a = Y ^ (2 * n + 6) := rfl
  have hLogNonneg_2 : ∀ j, dimA S j = c ^ j := fun j => rfl
  have hSc : S ≤ c := by omega
  have hc1 : 1 ≤ c := by omega
  have hDimEqDimBound_5 : dimA b 10 ≤ c ^ 10 := (DerivationCondSubmod.dimBound_8 10 hbSAux).trans (hLogNonneg_2 10).le
  have hDimEqDimBound_4 : dimA a' 7 ≤ c ^ 7 := (DerivationCondSubmod.dimBound_8 7 hGerm_2).trans (hLogNonneg_2 7).le
  have hmAImpl : finInf n b ≤ A := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hY' : Y = c ^ 13 * finInf n b := by rw [hY, hLogNonneg_2]
  clear_value a' b S c Y A L₁ L₂
  subst hY' hA
  clear hY
  have hHahnSeriesEq : 1 ≤ c ^ 13 * finInf n b := Nat.mul_pos (Nat.pow_pos hc1) hmpos
  have hFinInfEq_2 : c ^ 8 ≤ c ^ 13 * finInf n b :=
    (Nat.pow_le_pow_right hc1 (by norm_num)).trans (Nat.le_mul_of_pos_right _ hmpos)
  have hMatEqRhs : dimA b 10 * finInf n b ≤ c ^ 13 * finInf n b :=
    Nat.mul_le_mul_right _ (hDimEqDimBound_5.trans (Nat.pow_le_pow_right hc1 (by norm_num)))
  have hPowEqBy_762 : L₂ ≤ c ^ 8 * L := by
    have h1 : S * L ≤ c ^ 7 * L := Nat.mul_le_mul_right _ (hSc.trans (Nat.le_self_pow (by norm_num) c))
    have h2 : dimA a' 7 ≤ c ^ 7 * L := hDimEqDimBound_4.trans (Nat.le_mul_of_pos_right _ hL0Aux)
    have h3 : 2 * (c ^ 7 * L) ≤ c ^ 8 * L := by
      calc 2 * (c ^ 7 * L) ≤ c * (c ^ 7 * L) := Nat.mul_le_mul_right _ (by omega)
        _ = c ^ 8 * L := by rw [pow_succ' c 7, mul_assoc]
    omega
  have hAevalEq_19 : ∀ j, j ≤ 2 * n + 6 → (c ^ 13 * finInf n b) ^ j * L ≤ finInf (n + 1) a * L := fun j hj => by
    rw [hmult]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hHahnSeriesEq hj)
  have hDimEqBy_12 : 𝒢.DisjointSubgroupEquivCond a' X L₁ (L₁ + dimA a' 7) J := by
    refine hLAux updateAux_19 hTypeAux_9 (hs.trans hLeRflEq_4) (hGerm_2.trans hLeMulOfPosRightEq_3) hValueNonneg_118 ?_
    rw [← hL₂]
    calc L₂ ≤ c ^ 8 * L := hPowEqBy_762
      _ ≤ (c ^ 13 * finInf n b) ^ 1 * L := Nat.mul_le_mul_right _ (by rw [pow_one]; exact hFinInfEq_2)
      _ ≤ _ := hAevalEq_19 1 (by omega)
  have hGerm_4 : 𝒢.LinearIndependentRowCond a X L₁ J f v u :=
    hcardMono updateAux_19 le_rfl (hL₁ ▸ Nat.le_mul_of_pos_left L (by omega)) hX hJA hDerivationEqBy
  rcases germAux_21 𝒢 a a' k X L₁ r J ι β f v u hk hka hLeRflEq_11 hDimEqBy_12 hGerm_4 with hSA | hAlg
  ·
    rw [← hL₂] at hSA
    obtain ⟨m, f', frobFiber, modMonomAux⟩ := hSA
    have hElimEqBy_7 : 𝒢.LinearIndependentRowCond a' X L₂ J (Sum.elim f f') v u := by
      obtain ⟨-, hli, hbasis, hinv⟩ := hcardMono (L₂ := L₂) updateAux_19 hLeRflEq_4 (by omega) hX hJA hGerm_4
      exact ⟨frobFiber, linearIndependentElim_3 f f' hli, hbasis, hinv⟩
    have hDimEqBy_8 : 𝒢.DisjointSubgroupEquivCond b X L₂ ((dimA b 10 * finInf n b) ^ (2 * r + 3) * L₂) J := by
      refine hLAux updateAux_19 hTypeAux_9 (hs.trans (hLeRflEq_4.trans algebraMapAux_182)) (hbSAux.trans hLeAddRightEq_3) hLogEqLogNonneg_86 ?_
      calc (dimA b 10 * finInf n b) ^ (2 * r + 3) * L₂ ≤
            (c ^ 13 * finInf n b) ^ (2 * r + 3) * ((c ^ 13 * finInf n b) * L) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hMatEqRhs _) (hPowEqBy_762.trans (Nat.mul_le_mul_right _ hFinInfEq_2))
        _ = (c ^ 13 * finInf n b) ^ (2 * r + 3 + 1) * L := by rw [← mul_assoc, ← pow_succ]
        _ ≤ _ := hAevalEq_19 _ (by omega)
    have hG0Aux : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 2) ^ 2 * J / k :=
      div_nonneg (mul_nonneg (sq_nonneg _) hJA) (Nat.cast_nonneg k)
    have hΛ : -J ≤ -(J / k) := neg_le_neg (div_le_self hJA (by exact_mod_cast hk))
    obtain ⟨𝒢', X', L', m', r', b', f'', v', u', hr', hFHr, hInlEqBy_4, hQ'⟩ :=
      germAux_22 𝒢 a' b k (dimA b 10 * finInf n b) X L₂ r J _ (-(J / k)) (ι ⊕ Fin m) β (Sum.elim f f') v u hk
        (hka.trans hLeRflEq_4) hLeRflEq_48 (Nat.le_mul_of_pos_right _ hmpos) hDimEqBy_8 hElimEqBy_7 hG0Aux
        (elimAux_152 matrixCond_92 f f' v u hQ) hΛ (by rwa [neg_neg])
    have hFinInfEq : 𝒢'.DisjointSubgroupEquivCond b X' L' (finInf n b * L') J :=
      hLAux updateAux_19 hFHr hFHr.1 hFHr.2.1 hFHr.2.2.1 (Nat.mul_le_mul_right _ hmAImpl)
    exact ih 𝒢' b k X' L' r' J (Fin m') (Fin b') f'' v' u' (by omega) hk (hka.trans (hLeRflEq_4.trans algebraMapAux_182))
      hFinInfEq hInlEqBy_4 (germAux_3 (powLeMin_3 hrn hJA) hQ')
  ·
    rw [← hL₂] at hAlg
    have hDimEqBy_11 : 𝒢.DisjointSubgroupEquivCond S X L₂ (dimA S 11 * L₂) J := by
      refine hLAux updateAux_19 hTypeAux_9 (hs.trans (hLeRflEq_4.trans hGerm_2)) hLeAddRightEq_3 hLogEqLogNonneg_86 ?_
      calc dimA S 11 * L₂ ≤ c ^ 11 * (c ^ 8 * L) := Nat.mul_le_mul (le_of_eq (hLogNonneg_2 11)) hPowEqBy_762
        _ = c ^ 19 * L := by rw [← mul_assoc, ← pow_add]
        _ ≤ (c ^ 13) ^ 2 * L := by
          rw [← pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc1 (by norm_num))
        _ ≤ (c ^ 13 * finInf n b) ^ 2 * L := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
            (Nat.le_mul_of_pos_right _ hmpos) 2)
        _ ≤ _ := hAevalEq_19 2 (by omega)
    exact coreAux_101 𝒢 a' S k X L₂ r J ι β f v u hk (hka.trans hLeRflEq_4) hsym hDimEqBy_11
      (hcardMono (L₂ := L₂) updateAux_19 hLeRflEq_4 (by omega) hX hJA hGerm_4) hAlg
      (germAux_3 (mulLePow_102 (n + 1) k hJA) hQ)
end Arithmetic.V.SharpForm
end
end

/- P.M76428 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.RationalAbc
open Fintype (card)
/-- 归纳得 4 * n ^ 2 ≤ 2 ^ 2 ^ n。 -/ private theorem powBoundAux_1543 (n : ℕ) : 4 * n ^ 2 ≤ 2 ^ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h : 2 ^ 2 ^ (n + 1) = (2 ^ 2 ^ n) ^ 2 := by rw [pow_succ, pow_mul]
      have h1 : n + 1 ≤ 2 * n ^ 2 := by nlinarith
      rw [h]
      calc 4 * (n + 1) ^ 2 ≤ 4 * (2 * n ^ 2) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
        _ ≤ (4 * n ^ 2) ^ 2 := by nlinarith
        _ ≤ (2 ^ 2 ^ n) ^ 2 := Nat.pow_le_pow_left ih 2
/-- 证明 dimA a k ≤ dimA b l。 -/ private theorem dimBound_37 {a b k l : ℕ} (hab : a ≤ b) (existsDenCast : k ≤ l) : dimA a k ≤ dimA b l :=
  calc (1000 * (a + 1)) ^ k ≤ (1000 * (b + 1)) ^ k := Nat.pow_le_pow_left (by omega) k
    _ ≤ (1000 * (b + 1)) ^ l := Nat.pow_le_pow_right (by omega) existsDenCast
/-- 证明 dimA a k 为正。 -/ private theorem dimAPosForGrowth (a k : ℕ) : 0 < dimA a k := by
  unfold dimA
  exact pow_pos (by omega) k
/-- 证明 a ≤ dimA a k。 -/ private theorem aLeDim {a k : ℕ} (hk : 0 < k) : a ≤ dimA a k :=
  calc a ≤ 1000 * (a + 1) := by omega
    _ ≤ (1000 * (a + 1)) ^ k := Nat.le_self_pow hk.ne' _
/-- 估计 (s + 2) ^ 2 * t + 2 * t 的上界。 -/ private theorem logBound_6 {s t c : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : c ≤ t) :
    (s + 2) ^ 2 * t + 2 * t ≤ (s + 4) ^ 2 * t - c := by
  nlinarith [mul_nonneg hs ht]
/-- 证明条件 𝒢.GermCond_3 f v u G'。 -/ private theorem unfoldGerm {𝒢 : Germ ℚ} {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β] {r : ℕ}
    {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} {G G' : ℝ} (h : G' ≤ G)
    (hG : 𝒢.GermCond_3 f v u G) : 𝒢.GermCond_3 f v u G' := by
  unfold Germ.GermCond_3 ComputableFactorialCond at *
  obtain ⟨o, ho, hle, hb⟩ := hG
  exact ⟨o, ho, h.trans hle, hb⟩
/-- 证明条件 SubmodCondCond_41。 -/ theorem arithmeticAux_160 : SubmodCondCond_41 := by
  intro matrixCond_92 hExpGt updateAux_19 skelAux_3 germAux_22 emptyAux_14 𝒢 s a k X L J ι _ f hs hk hka hTypeAux_9 frobFiber overIndep_2
  obtain ⟨hM, -⟩ := skelAux_3
  have hsa : 𝒢.s ≤ a := hTypeAux_9.1
  have hALeL : a ≤ L := hTypeAux_9.2.1
  have hL : 0 < L := hTypeAux_9.2.2.1
  have hX : 2 ≤ X := hTypeAux_9.2.2.2.1
  have hLeRflEq_41 : a ≤ up s a := (hM s s a a le_rfl le_rfl).1
  have hLeRflEq_50 : up s a ≤ up s (up s a) := (hM s s (up s a) (up s a) le_rfl le_rfl).1
  have hLogEqLeRfl : up s (up s a) ≤ logAux_15 s (up s (up s a)) := (hM s s _ _ le_rfl le_rfl).2.2.1
  have hLogEq_284 : logAux_15 s (up s (up s a)) ≤ logAux_15 s (up s (up s a)) ^ 4 :=
    Nat.le_self_pow (by norm_num) _
  have hFinInfEqLeRfl_3 : 0 < finInf s (up s (up s a)) := (hM s s _ _ le_rfl le_rfl).2.2.2.2.1
  have hFinInfEqLeRfl : finInf s (up s a) ≤ finInf s (up s (up s a)) := (hM s s _ _ le_rfl hLeRflEq_50).2.2.2.2.2
  have hLeRflEq_26 : up 𝒢.s a ≤ up s a := (hM 𝒢.s s a a hs le_rfl).2.1
  have hLogNonneg_2 : dimA (up s a) 10 ≤ dimA (logAux_15 s (up s (up s a)) ^ 4) 13 :=
    dimBound_37 (hLeRflEq_50.trans (hLogEqLeRfl.trans hLogEq_284)) (by norm_num)
  have hFinInfEq_5 : finInf (s + 1) a =
      (dimA (logAux_15 s (up s (up s a)) ^ 4) 13 * finInf s (up s (up s a))) ^ (2 * s + 6) := by
    rw [finInf]
  have hcpos : 0 < dimA (logAux_15 s (up s (up s a)) ^ 4) 13 := dimAPosForGrowth _ _
  have hDimEq_19 : dimA (up s a) 10 ≤ dimA (logAux_15 s (up s (up s a)) ^ 4) 13 * finInf s (up s (up s a)) :=
    calc dimA (up s a) 10 ≤ dimA (logAux_15 s (up s (up s a)) ^ 4) 13 := hLogNonneg_2
      _ ≤ dimA (logAux_15 s (up s (up s a)) ^ 4) 13 * finInf s (up s (up s a)) := Nat.le_mul_of_pos_right _ hFinInfEqLeRfl_3
  have hFinInfEq_4 : finInf s (up s a) ≤ dimA (logAux_15 s (up s (up s a)) ^ 4) 13 * finInf s (up s (up s a)) :=
    calc finInf s (up s a) ≤ finInf s (up s (up s a)) := hFinInfEqLeRfl
      _ ≤ dimA (logAux_15 s (up s (up s a)) ^ 4) 13 * finInf s (up s (up s a)) := Nat.le_mul_of_pos_left _ hcpos
  have hA1 : 0 < dimA (logAux_15 s (up s (up s a)) ^ 4) 13 * finInf s (up s (up s a)) := Nat.mul_pos hcpos hFinInfEqLeRfl_3
  generalize hA : dimA (logAux_15 s (up s (up s a)) ^ 4) 13 * finInf s (up s (up s a)) = A at hFinInfEq_5 hDimEq_19 hFinInfEq_4 hA1
  have haAAux : up s a ≤ A := (aLeDim (by norm_num)).trans hDimEq_19
  have hL₁ : L ≤ A ^ 3 * L := Nat.le_mul_of_pos_left _ (pow_pos hA1 3)
  have hPowEq_673 : up s a ≤ A ^ 3 * L :=
    haAAux.trans ((Nat.le_self_pow (by norm_num) A).trans (Nat.le_mul_of_pos_right _ hL))
  have hFinInfEq_3 : 𝒢.DisjointSubgroupEquivCond a X L (finInf (s + 1) a * L) J := hTypeAux_9
  have hEmpty_3 := (updateAux_19 ℚ 𝒢 a X L).2.2.2.2.2.2 _ J hFinInfEq_3
  have hPowEqBy_443 : 𝒢.DisjointSubgroupEquivCond (up s a) X (A ^ 3 * L) (A ^ (2 * 𝒢.s + 3) * (A ^ 3 * L)) J := by
    refine (hEmpty_3.2 (up s a) (A ^ 3 * L) _ (hsa.trans hLeRflEq_41) hPowEq_673 (Nat.mul_pos (pow_pos hA1 3) hL)).1 ?_
    rw [hFinInfEq_5, ← mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA1 (by omega))
  have hspanA : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ Submodule.span 𝒢.K (Set.range 𝒢.D) := by
    intro d
    rw [(updateAux_19 ℚ 𝒢 a X L).2.2.1 d]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have htargetAux_2 := (updateAux_19 ℚ 𝒢 a X (A ^ 3 * L)).2.1 hX
  have hDerivationEqBy : 𝒢.LinearIndependentRowCond a X (A ^ 3 * L) J f 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) := by
    refine ⟨⟨⟨frobFiber.1.1, fun l => ⟨(updateAux_19 ℚ 𝒢 a X L).1 X _ (f l) (by omega) le_rfl hL₁ (frobFiber.1.2 l).1,
      (frobFiber.1.2 l).2⟩⟩, frobFiber.2⟩, overIndep_2, ⟨⟨?_, ?_⟩, by simp⟩, fun v _ h _ => hspanA _⟩
    · have he : (Sum.elim 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K)) =
          𝒢.D ∘ Equiv.sumEmpty (Fin 𝒢.s) Empty := by
        funext x; rcases x with x | x
        · rfl
        · exact x.elim
      rw [he]
      exact htargetAux_2.1.1.comp _ (Equiv.injective _)
    · rintro (x | x) i
      · exact htargetAux_2.1.2 x i
      · exact x.elim
  have hQ : 𝒢.GermCond_3 f 𝒢.D (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 0 := by
    have hrows : 𝒢.mvPIffEval (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) f = matrixEmpty ι := Matrix.ext fun e _ => e.elim
    unfold Germ.GermCond_3
    rw [hrows]
    exact (matrixCond_92.2 ι (Fin 𝒢.s) (𝒢.z.val ∘ f) (𝒢.mvPIffEval 𝒢.D f) 0).1.mpr le_rfl
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hJb := hEmpty_3.1
  have hkAux : (0 : ℝ) < k := by exact_mod_cast hk
  have hJ0Aux : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hX1)) hJb
  have hpowA : 4 * a ^ 2 ≤ 2 ^ size (finInf (s + 1) a * L) := by
    have hFinInfEqLeRfl_2 : 0 < finInf (s + 1) a := (hM (s + 1) (s + 1) a a le_rfl le_rfl).2.2.2.2.1
    have hFinInfEqLeMulOfPosLeft : a ≤ finInf (s + 1) a * L := hALeL.trans (Nat.le_mul_of_pos_left _ hFinInfEqLeRfl_2)
    have h2 : a ≤ 2 ^ (finInf (s + 1) a * L) := hFinInfEqLeMulOfPosLeft.trans (Nat.lt_two_pow_self).le
    unfold size
    exact (powBoundAux_1543 a).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h2))
  have hLogEqBy_52 : Real.log 12 ≤ 4 * Real.log 2 := by
    calc Real.log 12 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
      _ = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hLogEqLogLeLog : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have diffExp : (𝒢.s : ℝ) * Real.log 12 ≤ J / k := by
    rw [le_div_iff₀ hkAux]
    calc (𝒢.s : ℝ) * Real.log 12 * k = ((𝒢.s * k : ℕ) : ℝ) * Real.log 12 := by push_cast; ring
      _ ≤ ((a * a : ℕ) : ℝ) * (4 * Real.log 2) :=
          mul_le_mul (by exact_mod_cast Nat.mul_le_mul hsa hka) hLogEqBy_52 (Real.log_nonneg (by norm_num))
            (Nat.cast_nonneg _)
      _ = ((4 * a ^ 2 : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
      _ ≤ ((2 ^ size (finInf (s + 1) a * L) : ℕ) : ℝ) * Real.log X :=
          mul_le_mul (by exact_mod_cast hpowA) hLogEqLogLeLog (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
      _ ≤ J := hJb
  set Λ : ℝ := (s + 4) ^ 2 * J / k - 𝒢.s * Real.log 12 with exp162
  have ht0Aux : 0 ≤ J / k := div_nonneg hJ0Aux hkAux.le
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hΛ : ((s : ℝ) + 2) ^ 2 * J / k + 2 * J / k ≤ Λ := by
    rw [exp162, mul_div_assoc, mul_div_assoc, mul_div_assoc]
    exact logBound_6 hs0 ht0Aux diffExp
  have hValueNonneg_23 : 0 ≤ Λ := by
    have h1 : 0 ≤ ((s : ℝ) + 2) ^ 2 * J / k := by rw [mul_div_assoc]; exact mul_nonneg (sq_nonneg _) ht0Aux
    have h2 : 0 ≤ 2 * J / k := by rw [mul_div_assoc]; exact mul_nonneg (by norm_num) ht0Aux
    linarith only [h1, h2, hΛ]
  have hJBound_5 : -J ≤ Λ := by linarith only [hValueNonneg_23, hJ0Aux]
  rcases hExpGt ι (Fin 𝒢.s) (𝒢.z.val ∘ f) (𝒢.mvPIffEval 𝒢.D f) (Real.exp (-Λ)) (fun l => (frobFiber.1.2 l).2) overIndep_2
    (Real.exp_pos _) with modMonomAux | hSB
  · exfalso
    obtain ⟨𝒢', X', L', n, r', b, f', v', u', hr', hFHr, hInlEqBy_4, hHr_4⟩ :=
      germAux_22 𝒢 a (up s a) k A X (A ^ 3 * L) 𝒢.s J 0 Λ ι Empty f 𝒢.D _ hk hka hLeRflEq_26 hDimEq_19 hPowEqBy_443 hDerivationEqBy le_rfl hQ
        hJBound_5 modMonomAux
    have hr1 : (1 : ℝ) ≤ 𝒢.s := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le r') hr')
    have hs' : 𝒢'.s ≤ up s a := hFHr.1
    have hEmpty_2 : up s a ≤ L' := hFHr.2.1
    have hL' : 0 < L' := hFHr.2.2.1
    have hFinInfEq : 𝒢'.DisjointSubgroupEquivCond (up s a) X' L' (finInf s (up s a) * L') J :=
      (((updateAux_19 ℚ 𝒢' (up s a) X' L').2.2.2.2.2.2 _ J hFHr).2 (up s a) L' _ hs' hEmpty_2 hL').1
        (Nat.mul_le_mul_right _ hFinInfEq_4)
    refine emptyAux_14 s 𝒢' (up s a) k X' L' r' J (Fin n) (Fin b) f' v' u' (hr'.trans_le hs) hk (hka.trans hLeRflEq_41) hFinInfEq
      hInlEqBy_4 (unfoldGerm ?_ hHr_4)
    rw [min_eq_left (le_mul_of_one_le_left hValueNonneg_23 hr1)]
    linarith only [hΛ]
  · convert hSB using 1
    rw [Fintype.card_fin, Real.exp_neg, div_inv_eq_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 12),
      ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [exp162]
    ring
end Arithmetic.V.SharpForm
end
end

/- P.M47700 -/
section
namespace Arithmetic.V.SharpForm
/-- 证明 a + 3 ≤ 2 ^ (Nat.log 2 a + 3)。 -/ private theorem addLeLog_23 (a : ℕ) : a + 3 ≤ 2 ^ (Nat.log 2 a + 3) := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a
  have h1 : 1 ≤ 2 ^ Nat.log 2 a := Nat.one_le_two_pow
  rw [pow_succ] at h
  rw [pow_add]
  omega
/-- 估计 Nat.log 2 (up r a) + 3 的上界。 -/ private theorem logBound_503 (r a : ℕ) :
    Nat.log 2 (up r a) + 3 ≤ (Nat.log 2 a + 3) * (40 * (r + 1) ^ 2 + 1) := by
  have hu : up r a ≤ 2 ^ ((Nat.log 2 a + 3) * (40 * (r + 1) ^ 2)) := by
    unfold up
    calc (a + 3) ^ (40 * (r + 1) ^ 2) ≤ (2 ^ (Nat.log 2 a + 3)) ^ (40 * (r + 1) ^ 2) :=
          Nat.pow_le_pow_left (addLeLog_23 a) _
      _ = 2 ^ ((Nat.log 2 a + 3) * (40 * (r + 1) ^ 2)) := (pow_mul 2 _ _).symm
  have hl : Nat.log 2 (up r a) ≤ (Nat.log 2 a + 3) * (40 * (r + 1) ^ 2) := by
    calc Nat.log 2 (up r a) ≤ Nat.log 2 (2 ^ ((Nat.log 2 a + 3) * (40 * (r + 1) ^ 2))) :=
          Nat.log_mono_right hu
      _ = _ := Nat.log_pow (by norm_num) _
  rw [Nat.mul_succ]
  omega
/-- 估计 Nat.log 2 (up r (up r a)) + 3 的上界。 -/ private theorem logBound_605 (r a : ℕ) :
    Nat.log 2 (up r (up r a)) + 3 ≤ (Nat.log 2 a + 3) * (40 * (r + 1) ^ 2 + 1) ^ 2 := by
  calc Nat.log 2 (up r (up r a)) + 3 ≤ (Nat.log 2 (up r a) + 3) * (40 * (r + 1) ^ 2 + 1) :=
        logBound_503 r _
    _ ≤ (Nat.log 2 a + 3) * (40 * (r + 1) ^ 2 + 1) * (40 * (r + 1) ^ 2 + 1) :=
        Nat.mul_le_mul_right _ (logBound_503 r a)
    _ = _ := by ring
/-- 估计 dimA (logAux_15 r b ^ 4) 13 的上界。 -/ private theorem dimLePow_2 (r b M : ℕ) (hM : 1 ≤ M) (hb : Nat.log 2 b + 3 ≤ M) :
    dimA (logAux_15 r b ^ 4) 13 ≤ 2 ^ (32 ^ (r + 8) * M) := by
  have hS : logAux_15 r b ≤ 2 ^ (32 ^ (r + 3) * M) := by
    unfold logAux_15
    apply Nat.pow_le_pow_right (by norm_num)
    calc 32 ^ (r + 2) * (Nat.log 2 b + 6) ≤ 32 ^ (r + 2) * (32 * M) := Nat.mul_le_mul_left _ (by omega)
      _ = 32 ^ (r + 3) * M := by ring
  set E := 32 ^ (r + 3) * M * 4 with hE
  have mvPolyAux_11 : logAux_15 r b ^ 4 ≤ 2 ^ E := by
    calc logAux_15 r b ^ 4 ≤ (2 ^ (32 ^ (r + 3) * M)) ^ 4 := Nat.pow_le_pow_left hS 4
      _ = 2 ^ E := by rw [← pow_mul]
  have hE1 : 1 ≤ E := Nat.mul_pos (by positivity) (by positivity)
  have hPowEqOneLeTwoPow : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  have hc : 1000 * (logAux_15 r b ^ 4 + 1) ≤ 2 ^ (E + 11) := by
    rw [pow_add]
    omega
  have he : (E + 11) * 13 ≤ 32 ^ (r + 8) * M := by
    have : 32 ^ (r + 8) * M = 8388608 * E := by rw [hE]; ring
    omega
  calc dimA (logAux_15 r b ^ 4) 13 ≤ (2 ^ (E + 11)) ^ 13 := Nat.pow_le_pow_left hc 13
    _ = 2 ^ ((E + 11) * 13) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) he
/-- 证明给定的幂界。 -/ private theorem coeffLeCard (r : ℕ) :
    (32 ^ (r + 8) + (100 * (r + 1)) ^ (10 * (r + 1))) * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6) ≤
      (100 * (r + 1 + 1)) ^ (10 * (r + 1 + 1)) := by
  set T := (100 * (r + 1)) ^ (10 * (r + 1)) with hT
  have h1 : 32 ^ (r + 8) ≤ T :=
    calc 32 ^ (r + 8) ≤ 32 ^ (10 * (r + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ T := Nat.pow_le_pow_left (by omega) _
  have h3 : T ≤ (100 * (r + 2)) ^ (10 * (r + 1)) := Nat.pow_le_pow_left (by omega) _
  have h4 : 2 * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6) ≤ (100 * (r + 2)) ^ 10 := by
    have hk : 40 * (r + 1) ^ 2 + 1 ≤ 41 * (r + 2) ^ 2 := by
      have h12 : (r + 1) ^ 2 ≤ (r + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : 1 ≤ (r + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    have hs : 1 ≤ r + 2 := by omega
    calc 2 * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6) ≤ 2 * (41 * (r + 2) ^ 2) ^ 2 * (3 * (r + 2)) := by
          gcongr
          omega
      _ = (41 ^ 2 * 6) * (r + 2) ^ 5 := by ring
      _ ≤ 100 ^ 10 * (r + 2) ^ 10 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hs (by norm_num))
      _ = (100 * (r + 2)) ^ 10 := by ring
  calc (32 ^ (r + 8) + T) * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6)
      ≤ (T + T) * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6) := by gcongr
    _ = T * (2 * (40 * (r + 1) ^ 2 + 1) ^ 2 * (2 * r + 6)) := by ring
    _ ≤ (100 * (r + 2)) ^ (10 * (r + 1)) * (100 * (r + 2)) ^ 10 := Nat.mul_le_mul h3 h4
    _ = (100 * (r + 1 + 1)) ^ (10 * (r + 1 + 1)) := by rw [← pow_add]; ring_nf
/-- 估计 finInf r a 的上界。 -/ private theorem finInfLeLog (r a : ℕ) :
    finInf r a ≤ 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * (Nat.log 2 a + 3)) := by
  induction r generalizing a with
  | zero => simpa [finInf] using Nat.one_le_two_pow
  | succ r ih =>
    set b := up r (up r a)
    set ℓ := Nat.log 2 a + 3 with hℓ
    set M := ℓ * (40 * (r + 1) ^ 2 + 1) ^ 2 with hM
    have hb : Nat.log 2 b + 3 ≤ M := logBound_605 r a
    have hM1 : 1 ≤ M := Nat.mul_pos (by omega) (by positivity)
    have hC := dimLePow_2 r b M hM1 hb
    have hm : finInf r b ≤ 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * M) :=
      (ih b).trans (Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul_left _ hb))
    have hx : (32 ^ (r + 8) * M + (100 * (r + 1)) ^ (10 * (r + 1)) * M) * (2 * r + 6) ≤
        (100 * (r + 1 + 1)) ^ (10 * (r + 1 + 1)) * ℓ := by
      calc (32 ^ (r + 8) * M + (100 * (r + 1)) ^ (10 * (r + 1)) * M) * (2 * r + 6)
          = ((32 ^ (r + 8) + (100 * (r + 1)) ^ (10 * (r + 1))) * (40 * (r + 1) ^ 2 + 1) ^ 2 *
              (2 * r + 6)) * ℓ := by rw [hM]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ (coeffLeCard r)
    show (dimA (logAux_15 r b ^ 4) 13 * finInf r b) ^ (2 * r + 6) ≤ _
    calc (dimA (logAux_15 r b ^ 4) 13 * finInf r b) ^ (2 * r + 6)
        ≤ (2 ^ (32 ^ (r + 8) * M) * 2 ^ ((100 * (r + 1)) ^ (10 * (r + 1)) * M)) ^ (2 * r + 6) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hC hm) _
      _ = 2 ^ ((32 ^ (r + 8) * M + (100 * (r + 1)) ^ (10 * (r + 1)) * M) * (2 * r + 6)) := by
          rw [← pow_add, ← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hx
/-- 证明 up r a ≤ up r' a'。 -/ private theorem unfoldPowLePowLeftLe {r r' a a' : ℕ} (hr : r ≤ r') (ha : a ≤ a') : up r a ≤ up r' a' := by
  unfold up
  calc (a + 3) ^ (40 * (r + 1) ^ 2) ≤ (a' + 3) ^ (40 * (r + 1) ^ 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a' + 3) ^ (40 * (r' + 1) ^ 2) := Nat.pow_le_pow_right (by omega) (by gcongr)
/-- 证明 logAux_15 r a ≤ logAux_15 r' a'。 -/ private theorem logBound_480 {r r' a a' : ℕ} (hr : r ≤ r') (ha : a ≤ a') :
    logAux_15 r a ≤ logAux_15 r' a' := by
  unfold logAux_15
  have hl : Nat.log 2 a ≤ Nat.log 2 a' := Nat.log_mono_right ha
  apply Nat.pow_le_pow_right (by norm_num)
  gcongr
/-- 证明 a ≤ logAux_15 r a。 -/ private theorem aBound (r a : ℕ) : a ≤ logAux_15 r a := by
  unfold logAux_15
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a
  refine h.le.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  calc Nat.log 2 a + 1 ≤ Nat.log 2 a + 6 := by omega
    _ ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) := Nat.le_mul_of_pos_left _ (by positivity)
/-- 归纳得 finInf r a 为正。 -/ private theorem finInfPos (r a : ℕ) : 0 < finInf r a := by
  induction r generalizing a with
  | zero => simp [finInf]
  | succ r ih =>
    show 0 < (dimA (logAux_15 r (up r (up r a)) ^ 4) 13 * finInf r (up r (up r a))) ^ (2 * r + 6)
    have hc : 0 < dimA (logAux_15 r (up r (up r a)) ^ 4) 13 := by unfold dimA; positivity
    exact pow_pos (Nat.mul_pos hc (ih _)) _
/-- 归纳得 finInf r a ≤ finInf r a'。 -/ private theorem finInfBound_2 (r : ℕ) {a a' : ℕ} (ha : a ≤ a') : finInf r a ≤ finInf r a' := by
  induction r generalizing a a' with
  | zero => simp [finInf]
  | succ r ih =>
    have hb : up r (up r a) ≤ up r (up r a') := unfoldPowLePowLeftLe le_rfl (unfoldPowLePowLeftLe le_rfl ha)
    show (dimA (logAux_15 r (up r (up r a)) ^ 4) 13 * finInf r (up r (up r a))) ^ (2 * r + 6) ≤
      (dimA (logAux_15 r (up r (up r a')) ^ 4) 13 * finInf r (up r (up r a'))) ^ (2 * r + 6)
    have hc : dimA (logAux_15 r (up r (up r a)) ^ 4) 13 ≤ dimA (logAux_15 r (up r (up r a')) ^ 4) 13 := by
      unfold dimA
      have := logBound_480 (le_refl r) hb
      gcongr
    exact Nat.pow_le_pow_left (Nat.mul_le_mul hc (ih hb)) _
/-- 证明 a ≤ up r a。 -/ private theorem xLePow3 (r a : ℕ) : a ≤ up r a := by
  unfold up
  calc a ≤ a + 3 := by omega
    _ ≤ (a + 3) ^ (40 * (r + 1) ^ 2) := Nat.le_self_pow (by positivity) _
/-- 证明 finInf r a ≤ finInf (r + 1) a。 -/ private theorem finInfBound (r a : ℕ) : finInf r a ≤ finInf (r + 1) a := by
  show finInf r a ≤ (dimA (logAux_15 r (up r (up r a)) ^ 4) 13 * finInf r (up r (up r a))) ^ (2 * r + 6)
  have hc : 0 < dimA (logAux_15 r (up r (up r a)) ^ 4) 13 := by unfold dimA; positivity
  calc finInf r a ≤ finInf r (up r (up r a)) :=
        finInfBound_2 r ((xLePow3 r a).trans (xLePow3 r _))
    _ ≤ dimA (logAux_15 r (up r (up r a)) ^ 4) 13 * finInf r (up r (up r a)) := Nat.le_mul_of_pos_left _ hc
    _ ≤ _ := Nat.le_self_pow (by omega) _
/-- 证明条件 LogFinInfCond。 -/ theorem unfoldABound : LogFinInfCond := by
  unfold LogFinInfCond
  refine ⟨fun r r' a a' hr ha => ⟨xLePow3 r a, unfoldPowLePowLeftLe hr ha, aBound r a, logBound_480 hr ha,
    finInfPos r a, (finInfBound_2 r ha).trans ?_⟩, finInfLeLog⟩
  exact Nat.le_induction le_rfl (fun n _ h => h.trans (finInfBound n a')) r' hr
end Arithmetic.V.SharpForm
end

/- P.M04993 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Polynomial
/-- 反证得 a = b。 -/ private lemma aEqB_145 {k : Type*} [Field k] {n : ℕ}
    (hk : ∀ c : ℕ, 0 < c → c ≤ n ^ 2 → (c : k) ≠ 0) {a b : ℕ} (ha : a ≤ n ^ 2) (hb : b ≤ n ^ 2)
    (h : (a : k) = b) : a = b := by
  by_contra hNeA
  rcases Nat.lt_or_gt_of_ne hNeA with hab | hab
  · exact hk (b - a) (by omega) (by omega) (by rw [Nat.cast_sub hab.le, h, sub_self])
  · exact hk (a - b) (by omega) (by omega) (by rw [Nat.cast_sub hab.le, h, sub_self])
/-- 归纳得所列各项次数条件。 -/ private lemma natDegreeEqCoeff_12 {ι k : Type*} [CommRing k] (s : Finset ι) (f : ι → k[X])
    (d : ι → ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h0 := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact ⟨natDegree_mul_le_of_le h0 h1, by rw [coeff_mul_add_eq_of_natDegree_le h0 h1, h2]⟩
/-- 证明 N.det.natDegree ≤ ∑ r, d r 等条件。 -/ private lemma detEqCoeff {k : Type*} [CommRing k] {m : ℕ} (N : Matrix (Fin m) (Fin m) k[X])
    (d : Fin m → ℕ) (h : ∀ r j, (N r j).natDegree ≤ d r) :
    N.det.natDegree ≤ ∑ r, d r ∧
      N.det.coeff (∑ r, d r) = (of fun r j => (N r j).coeff (d r)).det := by
  rw [← det_transpose, det_apply', ← det_transpose (of _), det_apply']
  have hσ : ∀ σ : Equiv.Perm (Fin m), (∏ i, Nᵀ (σ i) i).natDegree ≤ ∑ r, d r ∧
      (∏ i, Nᵀ (σ i) i).coeff (∑ r, d r) =
        ∏ i, (of fun r j => (N r j).coeff (d r))ᵀ (σ i) i := fun σ => by
    simpa using natDegreeEqCoeff_12 Finset.univ (fun i => N i (σ i)) d fun i _ => h i (σ i)
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    calc _ ≤ _ := natDegree_mul_le
      _ ≤ 0 + ∑ r, d r := add_le_add (by simp) (hσ σ).1
      _ = _ := zero_add _
  · rw [finsetSum_coeff]
    exact Finset.sum_congr rfl fun σ _ => by rw [coeff_intCast_mul, (hσ σ).2]
/-- 选取 τ 使 (B.submatrix id τ).det ≠ 0。 -/ private lemma submatrixNeZero {k : Type*} [Field k] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) k) (hB : LinearIndependent k B.row) :
    ∃ τ : Fin m → Fin n, (B.submatrix id τ).det ≠ 0 := by
  classical
  have hrange : LinearMap.range B.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    simpa [Matrix.rank] using hB.rank_matrix
  have hsurj : ∀ j : Fin m, ∃ v : Fin n → k, B *ᵥ v = Pi.single j 1 := fun j => by
    have hj : Pi.single j (1 : k) ∈ LinearMap.range B.mulVecLin := hrange ▸ Submodule.mem_top
    obtain ⟨v, hvAux⟩ := LinearMap.mem_range.1 hj
    exact ⟨v, by simpa using hvAux⟩
  choose c hc using hsurj
  let C : Matrix (Fin n) (Fin m) k := of fun l j => c j l
  have hBC : B * C = 1 := by
    ext i j
    have := congrFun (hc j) i
    simp only [mulVec, dotProduct] at this
    simp [Matrix.mul_apply, C, this, Pi.single_apply, Matrix.one_apply]
  have hexpAux : (B * C).det = ∑ τ : Fin m → Fin n, (∏ j, C (τ j) j) * (B.submatrix id τ).det := by
    rw [← det_transpose, transpose_mul]
    have mulLeAdd : Cᵀ * Bᵀ = fun j => ∑ l, C l j • Bᵀ l := by
      ext j i
      simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
    rw [mulLeAdd]
    change detRowAlternating (fun j => ∑ l, C l j • Bᵀ l) = _
    have h := (detRowAlternating (n := Fin m) (R := k)).toMultilinearMap.map_sum
      (fun j l => C l j • Bᵀ l)
    simp only [AlternatingMap.coe_multilinearMap] at h
    rw [h]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [AlternatingMap.map_smul_univ, smul_eq_mul, ← det_transpose (B.submatrix id τ)]
    rfl
  by_contra hallAux
  push Not at hallAux
  have : (B * C).det = 0 := by rw [hexpAux]; simp [hallAux]
  rw [hBC, det_one] at this
  exact one_ne_zero this
/-- 证明条件 MatrixLinearIndependentCond_3。 -/ theorem existsMaxImageUniv_5 : MatrixLinearIndependentCond_3 := by
  intro k _ m n B hB hk
  classical
  obtain ⟨τ₀, isSymm32⟩ := submatrixNeZero B hB
  obtain ⟨τ, hτ, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun τ : Fin m → Fin n => (B.submatrix id τ).det ≠ 0)
    (fun τ => ∑ r, (τ r : ℕ)) ⟨τ₀, by simpa using isSymm32⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ hmax
  set A := B.submatrix id τ with hA
  let E : Matrix (Fin m) (Fin n) k := of fun r l => (B.submatrix id (Function.update τ r l)).det
  have hcol : ∀ l, (fun r => E r l) = cramer A (fun i => B i l) := by
    intro l
    funext r
    rw [cramer_apply]
    simp only [E, of_apply]
    congr 1
    ext i s
    by_cases hs : s = r
    · subst hs
      simp [A]
    · simp [A, hs]
  have hMulLeExp_5 : A * E = A.det • B := by
    ext i l
    have := congrFun (mulVec_cramer A (fun i => B i l)) i
    rw [← hcol l] at this
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this
  have hHentry : ∀ r l, τ r < l → E r l = 0 := by
    intro r l hl
    by_contra hNeA
    have hle := hmax (Function.update τ r l) hNeA
    have hsum : ∀ f : Fin m → Fin n, ∑ s, (f s : ℕ) = f r + ∑ s ∈ Finset.univ.erase r, (f s : ℕ) :=
      fun f => (Finset.add_sum_erase _ _ (Finset.mem_univ r)).symm
    rw [hsum, hsum τ, Finset.sum_congr rfl fun s hs => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]] at hle
    simp only [Function.update_self] at hle
    have : (τ r : ℕ) < l := hl
    omega
  have hDetEq_27 : ∀ r, E r (τ r) = A.det := fun r => by simp [E, A]
  have hInjectiveEq_6 : Function.Injective τ := by
    intro a b hab
    by_contra hNeA
    exact hτ (det_zero_of_column_eq hNeA fun i => by simp [A, hab])
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective τ hInjectiveEq_6
  have hn2 : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
  let N : Matrix (Fin n) (Fin m) k[X] := of fun l j => C (((l : ℕ) : k) ^ (j : ℕ)) * X ^ (l : ℕ)
  have heval : ∀ x : k, ((E.map C * N).det).eval x =
      (E * of fun (l : Fin n) (j : Fin m) => ((l : ℕ) : k) ^ (j : ℕ) * x ^ (l : ℕ)).det := by
    intro x
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext r j
    simp [N, Matrix.mul_apply, eval_finsetSum]
  have hentry : ∀ r j, ((E.map C * N) r j).natDegree ≤ τ r ∧
      ((E.map C * N) r j).coeff (τ r) = A.det * ((τ r : ℕ) : k) ^ (j : ℕ) := by
    intro r j
    have hexpAux : (E.map C * N) r j = ∑ l, C (E r l * ((l : ℕ) : k) ^ (j : ℕ)) * X ^ (l : ℕ) := by
      simp [N, Matrix.mul_apply, map_mul, mul_assoc]
    rw [hexpAux]
    constructor
    · refine natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
      by_cases hl : τ r < l
      · simp [hHentry r l hl]
      · exact (natDegree_C_mul_X_pow_le _ _).trans (Fin.le_iff_val_le_val.1 (not_lt.1 hl))
    · rw [finsetSum_coeff, Finset.sum_eq_single (τ r)]
      · rw [coeff_C_mul_X_pow]
        simp [hDetEq_27]
      · intro l _ hl
        rw [coeff_C_mul_X_pow, ite_eq_right_iff]
        exact fun h => absurd (Fin.ext h.symm) hl
      · simp
  obtain ⟨hdegAux, hcoeff⟩ := detEqCoeff (E.map C * N) (fun r => (τ r : ℕ)) fun r j =>
    (hentry r j).1
  have hP : (E.map C * N).det ≠ 0 := by
    intro h0
    have htop : (of fun r j => ((E.map C * N) r j).coeff (τ r)).det ≠ 0 := by
      have : (of fun r j => ((E.map C * N) r j).coeff (τ r)) =
          of fun r j => (fun _ => A.det) r * vandermonde (fun r => ((τ r : ℕ) : k)) r j := by
        ext r j
        simp [(hentry r j).2, vandermonde_apply]
      rw [this, det_mul_column]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => hτ)
        (det_vandermonde_ne_zero_iff.2 fun a b hab => hInjectiveEq_6 (Fin.ext ?_))
      exact aEqB_145 hk (((τ a).isLt.le).trans hn2) (((τ b).isLt.le).trans hn2) hab
    rw [← hcoeff, h0, coeff_zero] at htop
    exact htop rfl
  by_contra hallAux
  push Not at hallAux
  apply hP
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun i : Fin (n ^ 2 + 1) => ((i : ℕ) : k)) ?_ ?_ ?_
  · intro a b hab
    exact Fin.ext (aEqB_145 hk (Nat.lt_succ_iff.1 a.isLt) (Nat.lt_succ_iff.1 b.isLt) hab)
  · intro i
    have hi := hallAux i (Nat.lt_succ_iff.1 i.isLt)
    rw [heval]
    have key : A.det * (E * of fun (l : Fin n) (j : Fin m) =>
        ((l : ℕ) : k) ^ (j : ℕ) * ((i : ℕ) : k) ^ (l : ℕ)).det =
        A.det ^ m * (B * of fun (l : Fin n) (j : Fin m) =>
        ((l : ℕ) : k) ^ (j : ℕ) * ((i : ℕ) : k) ^ (l : ℕ)).det := by
      rw [← det_mul, ← Matrix.mul_assoc, hMulLeExp_5, Matrix.smul_mul, det_smul, Fintype.card_fin]
    rw [hi, mul_zero] at key
    exact (mul_eq_zero.1 key).resolve_left hτ
  · calc (E.map C * N).det.natDegree ≤ ∑ r, (τ r : ℕ) := hdegAux
      _ ≤ ∑ _r : Fin m, n := Finset.sum_le_sum fun r _ => (τ r).isLt.le
      _ = m * n := by simp
      _ ≤ n * n := Nat.mul_le_mul_right n hmn
      _ < Fintype.card (Fin (n ^ 2 + 1)) := by simp [sq]
end Arithmetic.V.SharpForm
end
end

/- P.M42232 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
open Fintype (card)
namespace GermMvPolyCond
/-- 证明 P.support.card ≤ (D + 1) ^ card ι。 -/ theorem supportLeTotalDegree {ι : Type} [Fintype ι] {D : ℕ} (P : MvPolynomial ι ℤ)
    (h : P.totalDegree ≤ D) : P.support.card ≤ (D + 1) ^ card ι := by
  classical
  have key : ∀ m ∈ P.support, ∀ v, m v < D + 1 := by
    intro m hm v
    have h1 := le_totalDegree hm
    have h2 : m v ≤ m.sum fun _ e => e := by
      show m v ≤ ∑ v ∈ m.support, m v
      by_cases hvAux : v ∈ m.support
      · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) hvAux
      · simp [Finsupp.notMem_support_iff.mp hvAux]
    omega
  calc P.support.card = Fintype.card P.support := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (ι → Fin (D + 1)) := Fintype.card_le_of_injective
        (fun m v => ⟨(m : ι →₀ ℕ) v, key m m.2 v⟩) (by
          intro m m' h
          apply Subtype.ext
          ext v
          simpa using congrArg Fin.val (congrFun h v))
    _ = (D + 1) ^ card ι := by simp
/-- 估计 (supportCoeff P : ℝ) 的上界。 -/ theorem supportCoeffLeCard_8 {ι : Type} [Fintype ι] {D : ℕ} {t : ℝ} (P : MvPolynomial ι ℤ)
    (hD : P.totalDegree ≤ D) (ht : ∀ e, Arithmetic.intHt (P.coeff e) ≤ t) :
    (supportCoeff P : ℝ) ≤ (((D + 1) ^ card ι : ℕ) : ℝ) * Real.exp t := by
  have hc : ∀ e, (((P.coeff e).natAbs : ℕ) : ℝ) ≤ Real.exp t := by
    intro e
    have h1 : (((P.coeff e).natAbs : ℕ) : ℝ) ≤ max 1 |((P.coeff e : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact le_max_right _ _
    refine h1.trans ?_
    rw [← Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact Real.exp_le_exp.2 (ht e)
  unfold supportCoeff
  rw [Nat.cast_sum]
  calc (∑ e ∈ P.support, (((P.coeff e).natAbs : ℕ) : ℝ)) ≤ ∑ _e ∈ P.support, Real.exp t :=
        Finset.sum_le_sum fun e _ => hc e
    _ = (P.support.card : ℝ) * Real.exp t := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact_mod_cast supportLeTotalDegree P hD
/-- 证明 Arithmetic.intHt c ≤ S * Real.log Y。 -/ theorem arithmeticLeLog_4 {c : ℤ} {Y S : ℕ} (hY : 1 ≤ Y) (hc : c.natAbs ≤ Y ^ S) :
    Arithmetic.intHt c ≤ S * Real.log Y := by
  unfold Arithmetic.intHt
  rw [← Real.log_pow]
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply max_le
  · exact one_le_pow₀ (by exact_mod_cast hY)
  · have h : (((c.natAbs : ℕ) : ℝ)) ≤ ((Y ^ S : ℕ) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_natAbs, Int.cast_abs] at h
    push_cast at h
    exact h
/-- 估计 Real.log ((size n : ℝ) + 1) 的上界。 -/ theorem logLePow_112 (n : ℕ) : Real.log ((size n : ℝ) + 1) ≤ 2 ^ (n + 1) := by
  have h0 : size n + 1 ≤ 2 ^ (2 ^ n + 1) := by
    unfold size; rw [pow_succ]; have := Nat.one_le_two_pow (n := 2 ^ n); omega
  have h1 : (size n : ℝ) + 1 ≤ (2 : ℝ) ^ (2 ^ n + 1) := by exact_mod_cast h0
  have h2 : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega
  calc Real.log ((size n : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (2 ^ n + 1)) :=
        Real.log_le_log (by positivity) h1
    _ = ((2 ^ n + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ ((2 ^ n + 1 : ℕ) : ℝ) * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    _ ≤ 2 ^ (n + 1) := by rw [mul_one]; exact_mod_cast h2
/-- 证明 Arithmetic.intHt c ≤ J / Q。 -/ theorem arithmeticBound_25 {c : ℤ} {Q : ℕ} {J : ℝ} (hQ : 0 < Q) (h : (Q : ℝ) * Arithmetic.intHt c ≤ J) :
    Arithmetic.intHt c ≤ J / Q := by
  rw [le_div_iff₀ (by exact_mod_cast hQ)]
  linarith
/-- 证明 (m : ℝ) * Arithmetic.intHt c ≤ J。 -/ theorem arithmeticLeJ_2 {m S X N a n k : ℕ} {J : ℝ} {c : ℤ} (hX : 2 ≤ X) (hS : (0 : ℝ) < S)
    (hk : k ≤ a) (hc : c.natAbs ≤ max X N ^ S)
    (hN : (N : ℝ) ≤ (((size n + 1) ^ k : ℕ) : ℝ) * Real.exp (J / ((2 * (m + 1) * S : ℕ) : ℝ)))
    (hJA : ((m * S : ℕ) : ℝ) * (Real.log X + a * 2 ^ (n + 1)) ≤ J / 2) :
    (m : ℝ) * Arithmetic.intHt c ≤ J := by
  push_cast at hN hJA
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hLogEqLogLeLog : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hJ0Aux : 0 ≤ J := by
    have : 0 ≤ (m : ℝ) * S * (Real.log X + a * 2 ^ (n + 1)) := by positivity
    linarith
  set t : ℝ := J / (2 * (m + 1) * S) with ht
  have ht0Aux : 0 ≤ t := by positivity
  set B : ℝ := ((size n : ℝ) + 1) ^ k * Real.exp t with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [(by positivity : (0 : ℝ) ≤ size n)])) (Real.one_le_exp ht0Aux)
  have hXLeMax : ((max X N : ℕ) : ℝ) ≤ X * B := by
    rw [Nat.cast_max]
    apply max_le <;> nlinarith
  have hLogEqBy_165 : Real.log (max X N : ℕ) ≤ Real.log X + a * 2 ^ (n + 1) + t := by
    have hXPos : (0 : ℝ) < X := by linarith
    have h3 : 0 ≤ Real.log ((size n : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(by positivity : (0 : ℝ) ≤ size n)])
    have h1 := logLePow_112 n
    have h2 : (k : ℝ) ≤ a := by exact_mod_cast hk
    calc Real.log (max X N : ℕ) ≤ Real.log (X * B) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < max X N)) hXLeMax
      _ = Real.log X + k * Real.log ((size n : ℝ) + 1) + t := by
          rw [hB, Real.log_mul hXPos.ne' (by positivity), Real.log_mul (by positivity)
            (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
          ring
      _ ≤ Real.log X + a * 2 ^ (n + 1) + t := by
          have : (k : ℝ) * Real.log ((size n : ℝ) + 1) ≤ a * 2 ^ (n + 1) :=
            mul_le_mul h2 h1 h3 (by positivity)
          linarith
  have hlpAux := arithmeticLeLog_4 (by omega : 1 ≤ max X N) hc
  have hMulEqBy_153 : (m : ℝ) * S * t ≤ J / 2 := by
    rw [ht, show (m : ℝ) * S * (J / (2 * (m + 1) * S)) = m * J / (2 * (m + 1)) by
      field_simp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc (m : ℝ) * Arithmetic.intHt c ≤ m * (S * Real.log (max X N : ℕ)) :=
        mul_le_mul_of_nonneg_left hlpAux hm0
    _ ≤ m * (S * (Real.log X + a * 2 ^ (n + 1) + t)) := by gcongr
    _ = m * S * (Real.log X + a * 2 ^ (n + 1)) + m * S * t := by ring
    _ ≤ J / 2 + J / 2 := add_le_add hJA hMulEqBy_153
    _ = J := by ring
end GermMvPolyCond
open GermMvPolyCond in
/-- 证明条件 GermMvPolyCond。 -/ theorem sizeDim_3 : GermMvPolyCond := by
  intro hR loc62 𝒢 a X L n L' m J β _ y H hs hβ hALeL hOneLeLog_2 hn hX hy hind hH toNatAux_17 hvalAux hJA
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = size (n + dimA a 1) := ⟨_, rfl⟩
  rw [← hS] at toNatAux_17 hJA
  set X' := max X (supportCoeff H) with hX'
  have hLeMaxOfLeLeftEq_2 : 2 ≤ X' := le_max_of_le_left hX
  have finsuppSingle_53 : MatDer X' (size n) H :=
    ⟨toNatAux_17.1, (le_max_right _ _).trans (Nat.le_self_pow (sizePos n).ne' _)⟩
  have hynAux : ∀ b, 𝒢.CoeffEvalH X' n (y b) := fun b =>
    𝒢.sizedAux_2 (by omega) (le_max_left _ _) hOneLeLog_2 (hy b)
  have hg : 𝒢.CoeffEvalH X' (n + dimA a 1) (aeval y H) :=
    (hR ℚ 𝒢 a X' n).2.2.2.1 β y H hs (hALeL.trans hOneLeLog_2) hLeMaxOfLeLeftEq_2 (nLePow_2 hβ) hynAux finsuppSingle_53
  have hg0 : aeval y H ≠ 0 := by
    intro h0
    have hmapAux : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
      apply hind
      rw [map_zero, MvPolynomial.aeval_map_algebraMap]
      exact h0
    exact hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hmapAux, map_zero]))
  obtain ⟨hgA, hgvImpl⟩ := mvPolyEq_3 𝒢.z y (fun b => (hy b).1) H
  obtain ⟨p, hp0, hpdeg, hpc, hpvImpl⟩ :=
    loc62 ℚ 𝒢 X' (n + dimA a 1) (aeval y H) hgA hg0 (hgvImpl.trans hvalAux) hg.2
  rw [← hS] at hpdeg hpc
  refine ⟨p, hp0, ⟨hpdeg.trans (by rw [hS]; exact sizeBound_2 hn), fun e => ?_⟩, hpvImpl⟩
  have hSPos : (0 : ℝ) < S := by rw [hS]; exact_mod_cast sizePos _
  have hQ : 0 < 2 * (m + 1) * S := by rw [hS]; exact Nat.mul_pos (by omega) (sizePos _)
  exact arithmeticLeJ_2 hX hSPos hβ (hpc e)
    (supportCoeffLeCard_8 H toNatAux_17.1 fun e' => arithmeticBound_25 hQ (toNatAux_17.2 e')) hJA
end Arithmetic.V.SharpForm
end
end

/- P.M80229 -/
section
namespace Arithmetic.V.SharpForm
/-- 由 dependentHlevel 推出 UnivDualCondCond。 -/ theorem linearIndependentSizeDim : UnivDualCondCond :=
  dependentHlevel linearIndependentAux_11 cardEquivFin_4 hTypesLog hnormOptionEquivLeft sizeDim_3 oneDim
end Arithmetic.V.SharpForm
end

/- P.M71020 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Polynomial
namespace CharZeroValSubringCond_18
variable {Ω : Type} [Field Ω] [CharZero Ω] (O : ValuationSubring Ω) (D : Derivation ℚ Ω Ω)
/-- 用导子定义 subringAux_313。 -/ private def subringAux_313 : Subring Ω :=
  { carrier := {y | y ∈ O ∧ D y ∈ O}
    mul_mem' := by
      rintro y z ⟨hy, hDy⟩ ⟨hz, hDz⟩
      refine ⟨mul_mem hy hz, ?_⟩
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem hy hDz) (mul_mem hz hDy)
    one_mem' := ⟨one_mem O, by rw [Derivation.map_one_eq_zero]; exact zero_mem O⟩
  , add_mem' := by
      rintro y z ⟨hy, hDy⟩ ⟨hz, hDz⟩
      exact ⟨add_mem hy hz, by rw [map_add]; exact add_mem hDy hDz⟩
    zero_mem' := ⟨zero_mem O, by rw [map_zero]; exact zero_mem O⟩
    neg_mem' := by
      rintro y ⟨hy, hDy⟩
      exact ⟨neg_mem hy, by rw [map_neg]; exact neg_mem hDy⟩ }
omit [CharZero Ω] in
/-- 证明 O.valuation (y * z) < 1。 -/ private lemma valuationLtOne_26 {y z : Ω} (hy : y ∈ O) (hz : O.valuation z < 1) :
    O.valuation (y * z) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff y).mpr hy)) hz
/-- 用赋值定义 idealSubring_2。 -/ private def idealSubring_2 : Ideal (subringAux_313 O D) :=
  { carrier := {y | O.valuation (y : Ω) < 1 ∧ O.valuation (D y) < 1}
  , add_mem' := by
      rintro y z ⟨hy, hDy⟩ ⟨hz, hDz⟩
      refine ⟨?_, ?_⟩
      · simpa using O.valuation.map_add_lt hy hz
      · simpa using O.valuation.map_add_lt hDy hDz
    zero_mem' := by simp
    smul_mem' := by
      rintro ⟨c, hc, hDrestrict⟩ ⟨y, hy, hAevalEq_51⟩ ⟨hy', hDy⟩
      refine ⟨valuationLtOne_26 O hc hy', ?_⟩
      change O.valuation (D (c * y)) < 1
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact O.valuation.map_add_lt (valuationLtOne_26 O hc hDy)
        (by rw [mul_comm]; exact valuationLtOne_26 O hDrestrict hy') }
/-- 证明 D (y / z) = y / z * (D y / y - D z / z)。 -/ private lemma mulEq_364 (y z : Ω) (hz : z ≠ 0) : D (y / z) = y / z * (D y / y - D z / z) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
/-- 证明 d / ρ ∈ subringAux_313 O D。 -/ private lemma subringMembership_98 {ρ d : Ω} (hρ : ρ ≠ 0) (hd : O.valuation d ≤ O.valuation ρ)
    (valuationAux_94 : D ρ / ρ ∈ O) (hDd : D d / d ∈ O) : d / ρ ∈ subringAux_313 O D := by
  have h : d / ρ ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ hd zero_le
  refine ⟨h, ?_⟩
  rw [mulEq_364 D d ρ hρ]
  exact mul_mem h (sub_mem hDd valuationAux_94)
/-- 证明 O.valuation (ρ / d) < 1 等条件。 -/ private lemma valuationStrictBound_33 {ρ d : Ω} (hd : O.valuation ρ < O.valuation d)
    (valuationAux_94 : D ρ / ρ ∈ O) (hDd : D d / d ∈ O) :
    O.valuation (ρ / d) < 1 ∧ O.valuation (D (ρ / d)) < 1 := by
  have hd0Aux : d ≠ 0 := by
    rintro rfl
    rw [map_zero] at hd
    exact not_lt_of_ge zero_le hd
  have h : O.valuation (ρ / d) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le hd)).mpr hd
  refine ⟨h, ?_⟩
  rw [mulEq_364 D ρ d hd0Aux, mul_comm]
  exact valuationLtOne_26 O (sub_mem valuationAux_94 hDd) h
/-- 选取满足所列归属条件的 e。 -/ private lemma sumEq_649 {n m : ℕ} {a ρ : Ω} {x : Fin n → Ω} {U : Finset (Fin n)} {l : Fin n}
    (ha : a ≠ 0) (hρ : ρ ≠ 0) (hU : ∀ k, k ∈ U ↔ O.valuation (x l - x k) ≤ O.valuation ρ)
    (hcard : U.card = m + 1) (valuationAux_94 : D ρ / ρ ∈ O)
    (hDx : ∀ k, D (x l - x k) / (x l - x k) ∈ O) :
    ∃ e ∈ idealSubring_2 O D, (e : Ω) = polynomialHasseDeriv a x m l / (a * ρ * ∏ k ∈ Uᶜ, (x l - x k)) -
      ∑ k ∈ U, (x l - x k) / ρ := by
  have hlt : ∀ k ∈ Uᶜ, O.valuation ρ < O.valuation (x l - x k) := fun k hk =>
    lt_of_not_ge fun h => Finset.mem_compl.mp hk ((hU k).mpr h)
  have hNeA : ∀ k ∈ Uᶜ, x l - x k ≠ 0 := by
    intro k hk h
    have h' := hlt k hk
    rw [h, map_zero] at h'
    exact not_lt_of_ge zero_le h'
  have hu : ∀ k ∈ U, (x l - x k) / ρ ∈ subringAux_313 O D := fun k hk =>
    subringMembership_98 O D hρ ((hU k).mp hk) valuationAux_94 (hDx k)
  have hw : ∀ k ∈ Uᶜ, O.valuation (ρ / (x l - x k)) < 1 ∧
      O.valuation (D (ρ / (x l - x k))) < 1 := fun k hk =>
    valuationStrictBound_33 O D (hlt k hk) valuationAux_94 (hDx k)
  have hLogLeR : ∀ k ∈ Uᶜ, ρ / (x l - x k) ∈ subringAux_313 O D := fun k hk =>
    ⟨(O.valuation_le_one_iff _).mp (hw k hk).1.le, (O.valuation_le_one_iff _).mp (hw k hk).2.le⟩
  let A : (subringAux_313 O D)[X] := ∏ k ∈ U.attach, (X + C ⟨_, hu k k.2⟩)
  let B : (subringAux_313 O D)[X] := ∏ k ∈ Uᶜ.attach, (1 + C ⟨_, hLogLeR k k.2⟩ * X)
  have hB : B - 1 ∈ Ideal.map (C : subringAux_313 O D →+* (subringAux_313 O D)[X])
      (idealSubring_2 O D) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
    simp only [B, map_prod, map_add, map_one]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ?_, add_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _
      (show (⟨_, hLogLeR k k.2⟩ : subringAux_313 O D) ∈ idealSubring_2 O D from hw k k.2))
  have hcoeff : (A * (B - 1)).coeff m ∈ idealSubring_2 O D :=
    Ideal.mem_map_C_iff.mp (Ideal.mul_mem_left _ A hB) m
  refine ⟨_, hcoeff, ?_⟩
  set InrGtCond : Polynomial Ω := ∏ k ∈ U, (X + C ((x l - x k) / ρ)) with absoluteValueAux_13
  set PB : Polynomial Ω := ∏ k ∈ Uᶜ, (1 + C (ρ / (x l - x k)) * X) with logHt8
  have hAevalEq_96 : A.map (subringAux_313 O D).subtype = InrGtCond := by
    simp only [A, Polynomial.map_prod, Polynomial.map_add, map_X, map_C]
    exact Finset.prod_attach U (fun k => X + C ((x l - x k) / ρ))
  have hAlgebraMapEqAeval_6 : B.map (subringAux_313 O D).subtype = PB := by
    simp only [B, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_mul, map_X, map_C,
      Polynomial.map_one]
    exact Finset.prod_attach Uᶜ (fun k => 1 + C (ρ / (x l - x k)) * X)
  have hmapAux : ((A * (B - 1)).coeff m : Ω) = (InrGtCond * PB).coeff m - InrGtCond.coeff m := by
    have h := Polynomial.coeff_map (subringAux_313 O D).subtype (p := A * (B - 1)) m
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, hAevalEq_96, hAlgebraMapEqAeval_6, mul_sub,
      mul_one, coeff_sub] at h
    exact h.symm
  have hA : InrGtCond.coeff m = ∑ k ∈ U, (x l - x k) / ρ := by
    rw [absoluteValueAux_13, Finset.prod_X_add_C_coeff _ _ (by rw [hcard]; omega), hcard,
      Nat.add_sub_cancel_left, Finset.powersetCard_one, Finset.sum_map]
    simp
  have hprodA : ∏ k ∈ Uᶜ, (x l - x k) ≠ 0 := Finset.prod_ne_zero_iff.mpr hNeA
  have hQ : ((polynomialAux_23 a x).comp (X + C (x l))).comp (C ρ * X) =
      C (a * ρ ^ (m + 1) * ∏ k ∈ Uᶜ, (x l - x k)) * (InrGtCond * PB) := by
    have h1 : ((polynomialAux_23 a x).comp (X + C (x l))).comp (C ρ * X) =
        C a * ∏ k, (C ρ * X + C (x l - x k)) := by
      simp only [polynomialAux_23, mul_comp, prod_comp, sub_comp, add_comp, X_comp, C_comp]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [C_sub]
      ring
    have h2 : ∏ k ∈ U, (C ρ * X + C (x l - x k)) = C (ρ ^ (m + 1)) * InrGtCond := by
      rw [absoluteValueAux_13, C_pow, ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [mul_add, ← C_mul, mul_div_cancel₀ _ hρ]
    have h3 : ∏ k ∈ Uᶜ, (C ρ * X + C (x l - x k)) = C (∏ k ∈ Uᶜ, (x l - x k)) * PB := by
      rw [logHt8, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [mul_add, mul_one, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ (hNeA k hk)]
      ring
    rw [h1, ← Finset.prod_mul_prod_compl U, h2, h3, C_mul, C_mul]
    ring
  have hP : (InrGtCond * PB).coeff m = polynomialHasseDeriv a x m l / (a * ρ * ∏ k ∈ Uᶜ, (x l - x k)) := by
    have h := congrArg (fun p => p.coeff m) hQ
    simp only [comp_C_mul_X_coeff, coeff_C_mul] at h
    rw [← taylor_apply, taylor_coeff] at h
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero ha hρ) hprodA)]
    apply mul_right_cancel₀ (pow_ne_zero m hρ)
    rw [polynomialHasseDeriv, h]
    ring
  rw [hmapAux, hP, hA]
end CharZeroValSubringCond_18
open CharZeroValSubringCond_18 in
/-- 证明条件 CharZeroValSubringCond_18。 -/ theorem hcardAux : CharZeroValSubringCond_18 := by
  intro Ω _ _ O n m a ρ x U l ha hρ hU hcard η
  refine ⟨?_, fun D valuationAux_94 hDx => ?_⟩
  · obtain ⟨e, he, hη⟩ := sumEq_649 O 0 ha hρ hU hcard (by simp) (by simp)
    have h : η = (e : Ω) := hη.symm
    rw [h]
    exact he.1
  · obtain ⟨e, he, hη⟩ := sumEq_649 O D ha hρ hU hcard valuationAux_94 hDx
    have h : η = (e : Ω) := hη.symm
    rw [h]
    exact he.2
end Arithmetic.V.SharpForm
end
end

/- P.M44090 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
open MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.NumberFieldSide (supportCoeff)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst CharZeroMvPolyCond_8)
namespace LiftCondDimCondCond
/-- 给出 aeval x (subst p P) 的等价表达式。 -/ theorem aevalEq_15 {σ υ : Type} (p : σ → ℚ) (x : υ → ℚ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    aeval x (subst p P) = aeval (Sum.elim p x) P := by
  unfold subst
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k h =>
    simp only [map_mul, h]
    rcases k with a | b <;> simp
/-- 给出 subst p (pderiv (Sum.inr i) P) 的等价表达式。 -/ theorem pderivEq_5 {σ υ : Type} [DecidableEq υ] (p : σ → ℚ) (i : υ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    subst p (pderiv (Sum.inr i) P) = pderiv i (subst p P) := by
  unfold subst
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k h =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, h]
    rcases k with a | b
    · simp
    · by_cases hb : b = i
      · subst hb
        simp
      · have hb' : (Sum.inr b : σ ⊕ υ) ≠ Sum.inr i := fun e => hb (Sum.inr_injective e)
        simp [pderiv_X_of_ne hb', pderiv_X_of_ne hb]
/-- 给出 subst p (rename (Sum.map id f) P) 的等价表达式。 -/ theorem renameEq_6 {σ υ renameEqMvPoly : Type} (p : σ → ℚ) (f : υ → renameEqMvPoly) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    subst p (rename (Sum.map id f) P) = rename f (subst p P) := by
  unfold subst
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k h =>
    simp only [map_mul, h]
    rcases k with a | b <;> simp
/-- 给出 subst 的计算公式。 -/ theorem foldrEq_28 {σ υ : Type} [DecidableEq υ] (p : σ → ℚ) (ℓ : List υ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    subst p (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) P) = ℓ.foldr (fun i Q => pderiv i Q) (subst p P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, pderivEq_5, ih]
/-- 证明 (subst p P).totalDegree ≤ P.totalDegree。 -/ theorem totalDegreeBound_2 {σ υ : Type} (p : σ → ℚ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    (subst p P).totalDegree ≤ P.totalDegree := by
  unfold subst
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans (le_totalDegree hm))
  refine (totalDegree_pow _ _).trans ?_
  rcases k with a | b
  · simp
  · simp [totalDegree_X]
/-- 归纳得所列各项总次数条件。 -/ theorem foldrLeTotalDegree {α κ : Type} (e : α → κ) (ℓ : List α) (P : MvPolynomial κ ℤ) :
    (ℓ.foldr (fun i Q => pderiv (e i) Q) P).totalDegree ≤ P.totalDegree ∧
      supportCoeff (ℓ.foldr (fun i Q => pderiv (e i) Q) P) ≤ P.totalDegree ^ ℓ.length * supportCoeff P := by
  induction ℓ with
  | nil => simp
  | cons i ℓ ih =>
    refine ⟨(MvPolyBddDegreeCond.pderivEqZero _ _).trans ih.1, ?_⟩
    calc supportCoeff (pderiv (e i) (ℓ.foldr (fun i Q => pderiv (e i) Q) P))
        ≤ (ℓ.foldr (fun i Q => pderiv (e i) Q) P).totalDegree * supportCoeff (ℓ.foldr (fun i Q => pderiv (e i) Q) P) :=
          MvPolyBddDegreeCond.supportCoeffLeTotalDegree _ _
      _ ≤ P.totalDegree * (P.totalDegree ^ ℓ.length * supportCoeff P) := Nat.mul_le_mul ih.1 ih.2
      _ = P.totalDegree ^ (i :: ℓ).length * supportCoeff P := by rw [List.length_cons, pow_succ]; ring
end LiftCondDimCondCond
open LiftCondDimCondCond in
/-- 证明条件 LiftCondDimCondCond。 -/ theorem hzeroHx : LiftCondDimCondCond := by
  intro hCutEqMin σ τ _ _ p U ρ ω H het hNeA hzeroA
  have hx' : ∃ x' : U → ℚ, (∀ t : U, (t : τ) ∈ (∅ : Finset τ) → x' t = ω t) ∧ aeval x' (subst p H) ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hNeA (MvPolynomial.funext fun x => ?_)
    simpa [MvPolynomial.coe_aeval_eq_eval] using hc x (by simp)
  have hvan : aeval (fun t : U => ω t) (subst p H) = 0 := by
    rw [aevalEq_15]
    exact hzeroA
  obtain ⟨ℓ, j, -, hlen, hHx_4⟩ := hCutEqMin τ ℚ ℚ U ∅ (fun i => subst p (ρ i)) ω (subst p H) het hx' hvan
  have hsize := foldrLeTotalDegree (Sum.inr : U → σ ⊕ U) ℓ H
  have hD : ℓ.length ≤ H.totalDegree := hlen.trans (totalDegreeBound_2 p H)
  refine ⟨j, j.2, rename (Sum.map id Subtype.val) (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) H),
    (totalDegree_rename_le _ _).trans hsize.1, ?_, ?_⟩
  · refine (MvPolyBddDegreeCond.supportCoeffBound_9 _ _).trans (hsize.2.trans (Nat.mul_le_mul_right _ ?_))
    rcases Nat.eq_zero_or_pos H.totalDegree with h0 | hpos
    · have hl : ℓ.length = 0 := by omega
      rw [h0, hl]
    · exact Nat.pow_le_pow_right hpos hD
  · have hupd : (fun i => subst p (Function.update ρ (j : τ)
        (rename (Sum.map id Subtype.val) (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) H)) i)) =
        Function.update (fun i => subst p (ρ i)) (j : τ)
          (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) (subst p H))) := by
      funext i
      rw [Function.apply_update (fun _ => subst p) ρ (j : τ), renameEq_6, foldrEq_28]
    rw [hupd]
    exact hHx_4
end Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
end
end

/- P.M71340 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
open MvPolynomial
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
namespace MvPolyTotalDegreeCond_39
variable {σ υ : Type}
/-- 证明 ₀ 所需的性质。 -/ theorem injectiveGtSumElim (β : υ →₀ ℕ) : Function.Injective fun a : σ →₀ ℕ => a.sumElim β := by
  intro a a' h
  have := congrArg (fun s => (Finsupp.sumFinsuppEquivProdFinsupp s).1) h
  simpa [← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply] using this
/-- 证明两组条件等价。 -/ theorem sumElimIff (a a' : σ →₀ ℕ) (b b' : υ →₀ ℕ) : a.sumElim b = a'.sumElim b' ↔ a = a' ∧ b = b' := by
  rw [← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply (a, b), ← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply (a', b'),
    Finsupp.sumFinsuppEquivProdFinsupp.symm.injective.eq_iff, Prod.mk.injEq]
/-- 用系数定义 zRange。 -/ def zRange (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) : MvPolynomial σ ℤ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.comapDomain (fun a : σ →₀ ℕ => a.sumElim β) H.coeff
    (injectiveGtSumElim β).injOn)
/-- 给出 (zRange β H).coeff a 的等价表达式。 -/ theorem coeffEq_314 (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) (a : σ →₀ ℕ) :
    (zRange β H).coeff a = H.coeff (a.sumElim β) := by
  rfl
/-- 给出 zRange β (H₁ + H₂) 的等价表达式。 -/ theorem addBd163 (β : υ →₀ ℕ) (H₁ H₂ : MvPolynomial (σ ⊕ υ) ℤ) : zRange β (H₁ + H₂) = zRange β H₁ + zRange β H₂ := by
  ext a
  simp [coeffEq_314]
/-- 由外延性得条件 zRange。 -/ theorem monomialEq_48 [DecidableEq σ] [DecidableEq υ] (β b : υ →₀ ℕ) (a : σ →₀ ℕ) (c : ℤ) :
    zRange β (monomial (a.sumElim b) c) = if b = β then monomial a c else 0 := by
  ext x
  rw [coeffEq_314, coeff_monomial]
  by_cases hb : b = β <;> by_cases ha : a = x <;> simp [hb, ha, coeff_monomial, sumElimIff]
/-- 给出 (subst p H).coeff β 的等价表达式。 -/ theorem coeffEqAeval_2 (p : σ → ℚ) (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) :
    (subst p H).coeff β = aeval p (zRange β H) := by
  classical
  induction H using MvPolynomial.induction_on' with
  | monomial s c =>
    obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective s
    rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, monomialEq_48]
    have hX : (b.prod fun i k => (X i : MvPolynomial υ ℚ) ^ k) = monomial b 1 := by
      rw [monomial_eq, C_1, one_mul]
    have hC : (a.prod fun i k => (C (p i) : MvPolynomial υ ℚ) ^ k) = C (a.prod fun i k => p i ^ k) := by
      simp [map_finsuppProd]
    simp only [subst, aeval_monomial, Finsupp.prod_sumElim, Function.comp_def, Sum.elim_inl, Sum.elim_inr, hX, hC,
      C_mul_monomial, mul_one]
    rw [eq_intCast, ← map_intCast (C : ℚ →+* MvPolynomial υ ℚ), C_mul_monomial, coeff_monomial]
    by_cases hb : b = β <;> simp [hb, aeval_monomial]
  | add H₁ H₂ h₁ h₂ =>
    rw [subst, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← subst, ← subst, h₁, h₂, addBd163, map_add]
/-- 证明 (zRange β H).totalDegree ≤ H.totalDegree。 -/ theorem totalDegreeBound_44 (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) :
    (zRange β H).totalDegree ≤ H.totalDegree := by
  refine Finset.sup_le fun a ha => ?_
  have hs : a.sumElim β ∈ H.support := by
    rw [mem_support_iff, ← coeffEq_314]; exact mem_support_iff.mp ha
  refine le_trans ?_ (le_totalDegree hs)
  rw [Finsupp.sum_sumElim]
  exact Nat.le_add_right _ _
end MvPolyTotalDegreeCond_39
open MvPolyTotalDegreeCond_39 in
/-- 证明条件 MvPolyTotalDegreeCond_39。 -/ theorem mvPolyNeZeroIff : MvPolyTotalDegreeCond_39 := by
  intro σ υ p H hH hsub
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hH
  obtain ⟨⟨a, β⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective s
  rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply] at hs
  refine ⟨zRange β H, ?_, totalDegreeBound_44 β H, fun b => ⟨b.sumElim β, coeffEq_314 β H b⟩, ?_⟩
  · exact MvPolynomial.ne_zero_iff.mpr ⟨a, by rwa [coeffEq_314]⟩
  · rw [← coeffEqAeval_2, hsub]
    rfl
end Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
end
end

/- P.M96325 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
open MvPolynomial
open Arithmetic.submoduleMatrix.NumberFieldSide (supportCoeff)
open Fintype (card)
namespace MvPolyCardCond_40
/-- 证明 c.natAbs ≤ ⌈Real.exp (J / m)⌉₊。 -/ theorem natAbsLeExp_4 {c : ℤ} {m : ℕ} {J : ℝ} (hm : 0 < m) (h : (m : ℝ) * Arithmetic.intHt c ≤ J) :
    c.natAbs ≤ ⌈Real.exp (J / m)⌉₊ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have diffExp : Real.log (max 1 |(c : ℝ)|) ≤ J / m := by
    rw [le_div_iff₀ hm', mul_comm]; exact h
  have hpos : (0 : ℝ) < max 1 |(c : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hexpAux : max 1 |(c : ℝ)| ≤ Real.exp (J / m) := (Real.log_le_iff_le_exp hpos).1 diffExp
  have habs : ((c.natAbs : ℕ) : ℝ) ≤ Real.exp (J / m) := by
    rw [Nat.cast_natAbs, Int.cast_abs]; exact (le_max_right _ _).trans hexpAux
  exact_mod_cast habs.trans (Nat.le_ceil _)
/-- 证明 H.support.card ≤ (D + 1) ^ card ι。 -/ theorem supportLeTotalDegree {ι : Type} [Fintype ι] (H : MvPolynomial ι ℤ) {D : ℕ} (hD : H.totalDegree ≤ D) :
    H.support.card ≤ (D + 1) ^ card ι := by
  classical
  have hle : ∀ s ∈ H.support, ∀ i, s i < D + 1 := fun s hs i =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf i hs).trans ((degreeOf_le_totalDegree H i).trans hD))
  calc H.support.card ≤ (Finset.univ : Finset (ι → Fin (D + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun s i => Fin.ofNat (D + 1) (s i))
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
        intro s hs t ht hst
        ext i
        have := congrArg (fun f : ι → Fin (D + 1) => (f i : ℕ)) hst
        simpa [Fin.val_ofNat, Nat.mod_eq_of_lt (hle s hs i), Nat.mod_eq_of_lt (hle t ht i)] using this
    _ = (D + 1) ^ card ι := by simp
/-- 证明 supportCoeff H ≤ H.support.card * E。 -/ theorem supportCoeffLeSupport {ι : Type} (H : MvPolynomial ι ℤ) {E : ℕ} (hE : ∀ s, (H.coeff s).natAbs ≤ E) :
    supportCoeff H ≤ H.support.card * E := by
  unfold supportCoeff
  simpa [smul_eq_mul] using Finset.sum_le_card_nsmul H.support _ E (fun s _ => hE s)
/-- 证明 size (ℓ + 2) = size ℓ ^ 4。 -/ theorem sizeEq_8 (ℓ : ℕ) : size (ℓ + 2) = size ℓ ^ 4 := by
  unfold size
  rw [← pow_mul, pow_add]
  norm_num
/-- 证明 2 ≤ size ℓ ∧ ℓ ≤ size ℓ。 -/ theorem sizeBound_36 (ℓ : ℕ) : 2 ≤ size ℓ ∧ ℓ ≤ size ℓ := by
  have h1 : ℓ < 2 ^ ℓ := Nat.lt_two_pow_self
  have h2 : 2 ^ ℓ < 2 ^ 2 ^ ℓ := Nat.lt_two_pow_self
  unfold size
  refine ⟨?_, by omega⟩
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)
end MvPolyCardCond_40
open MvPolyCardCond_40 in
/-- 证明条件 MvPolyCardCond_40。 -/ theorem sizeBoundSize : MvPolyCardCond_40 := by
  intro ι _ a ℓ m X J H hι ha hm hX hH
  obtain ⟨hD2Aux, hBddDegreeEq_5⟩ := sizeBound_36 ℓ
  set D := size ℓ
  set Y := max X ⌈Real.exp (J / m)⌉₊
  have hOneEq_12 : 2 ≤ Y := hX.trans (le_max_left _ _)
  have hcoeff : ∀ s, (H.coeff s).natAbs ≤ Y := fun s =>
    (natAbsLeExp_4 hm (hH.2 s)).trans (le_max_right _ _)
  have hl1Aux : supportCoeff H ≤ (D + 1) ^ card ι * Y :=
    (supportCoeffLeSupport H hcoeff).trans (Nat.mul_le_mul_right _ (supportLeTotalDegree H hH.1))
  have hk : card ι ≤ D := by omega
  have hPowEqLtTwoPowSelf_2 : D ≤ Y ^ D := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hOneEq_12 D)
  have hD1 : D + 1 ≤ D ^ 2 := by nlinarith
  have hexpAux : 3 * D ^ 2 + 1 ≤ D ^ 4 := by nlinarith
  calc D ^ D * supportCoeff H ≤ D ^ D * ((D + 1) ^ card ι * Y) := Nat.mul_le_mul_left _ hl1Aux
    _ ≤ D ^ D * ((D ^ 2) ^ D * Y) := by
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
        exact (Nat.pow_le_pow_left hD1 _).trans (Nat.pow_le_pow_right (by positivity) hk)
    _ = D ^ (3 * D) * Y := by ring
    _ ≤ (Y ^ D) ^ (3 * D) * Y := by gcongr
    _ = Y ^ (3 * D ^ 2 + 1) := by ring
    _ ≤ Y ^ D ^ 4 := Nat.pow_le_pow_right (by omega) hexpAux
    _ = Y ^ size (ℓ + 2) := by rw [sizeEq_8]
end Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
end
end

/- P.M74097 -/
section
namespace Arithmetic.V.SharpForm
open MvPolynomial
/-- 用导子定义 subringAux_482。 -/ private def subringAux_482 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) : Subring K :=
  { carrier := {x | D x = 0}
    mul_mem' {a b} (ha : D a = 0) (hb : D b = 0) := by
      change D (a * b) = 0
      rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    one_mem' := D.map_one_eq_zero
  , add_mem' {a b} (ha : D a = 0) (hb : D b = 0) := by
      change D (a + b) = 0
      rw [map_add, ha, hb, add_zero]
    zero_mem' := D.map_zero
    neg_mem' {a} (ha : D a = 0) := by
      change D (-a) = 0
      rw [map_neg, ha, neg_zero] }
/-- 给出 D (eval t P) 的等价表达式。 -/ private theorem evalEq_335 {K κ : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (t : κ → K) (i : κ) (ht : ∀ k, k ≠ i → D (t k) = 0) (P : MvPolynomial κ K)
    (hP : ∀ α, D (P.coeff α) = 0) : D (eval t P) = eval t (pderiv i P) * D (t i) := by
  classical
  obtain ⟨Q, rfl⟩ : P ∈ Set.range (map (subringAux_482 D).subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.mp hx
    exact ⟨⟨_, hP α⟩, rfl⟩
  clear hP
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, pderiv_C, map_zero, zero_mul, eval_C]
    exact a.2
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | mul_X p n h =>
    rw [map_mul, map_X, eval_mul, eval_X, Derivation.leibniz, h, smul_eq_mul, smul_eq_mul,
      pderiv_mul, eval_add, eval_mul, eval_mul, eval_X]
    by_cases hn : n = i
    · subst hn
      rw [pderiv_X_self, map_one]
      ring
    · rw [pderiv_X_of_ne hn, ht n hn, map_zero]
      ring
/-- 证明 (pderiv i P).totalDegree ≤ n。 -/ private theorem pderivEqZero {K κ : Type} [Field K] (i : κ) (P : MvPolynomial κ K)
    (n : ℕ) (hP : P.totalDegree ≤ n + 1) : (pderiv i P).totalDegree ≤ n := by
  classical
  apply Finset.sup_le
  intro m hm
  have h1 : m + Finsupp.single i 1 ∈ P.support := by
    rw [mem_support_iff] at hm ⊢
    intro h0
    apply hm
    rw [coeff_pderiv, h0, zero_mul]
  have h2 := (le_totalDegree h1).trans hP
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at h2
  omega
/-- 由外延性得 P = C (P.coeff 0)。 -/ private theorem fEqAlgebraMap {K κ : Type} [Field K] [CharZero K]
    (P : MvPolynomial κ K) (h : ∀ i, pderiv i P = 0) : P = C (P.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (Ne.symm hm)
    have hc : (pderiv i P).coeff (m - Finsupp.single i 1) = 0 := by
      rw [h i]
      rfl
    rw [coeff_pderiv,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))] at hc
    exact (mul_eq_zero.mp hc).resolve_right (Nat.cast_add_one_ne_zero _)
/-- 证明条件 CharZeroDerivationCond_10。 -/ theorem keyMvPoly_4 : CharZeroDerivationCond_10 := by
  intro K κ _ _ t v P hvAux hc he
  classical
  suffices key : ∀ (n : ℕ) (P : MvPolynomial κ K), P.totalDegree ≤ n →
      (∀ i α, v i (P.coeff α) = 0) → eval t P = 0 → P = 0 from key _ P le_rfl hc he
  intro n
  induction n with
  | zero =>
    intro P hd _ he
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hd)] at he ⊢
    rw [eval_C] at he
    rw [he, C_0]
  | succ n ih =>
    intro P hd hc he
    have hderAux : ∀ i, pderiv i P = 0 := fun i => by
      refine ih _ (pderivEqZero i P n hd) (fun j α => ?_) ?_
      · simp [coeff_pderiv, Derivation.leibniz, hc]
      · have h1 := evalEq_335 (v i) t i (fun k hk => (hvAux i k).mpr (Ne.symm hk)) P (hc i)
        rw [he, map_zero] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_right (fun h0 => (hvAux i i).mp h0 rfl)
    rw [fEqAlgebraMap P hderAux] at he ⊢
    rw [eval_C] at he
    rw [he, C_0]
end Arithmetic.V.SharpForm
end

/- P.M16591 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
open MvPolynomial Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst CharZeroMvPolyCond_8)
open Fintype (card)
namespace LiftCond
/-- 证明 size L ≤ size L'。 -/ theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
/-- 证明 size L 为正。 -/ theorem sizePos (L : ℕ) : 0 < size L := Nat.pow_pos (by norm_num)
/-- 证明多项式的次数及系数界。 -/ theorem sizeAux_2 {σ : Type} {X Y L L' : ℕ} {P : MvPolynomial σ ℤ} (hP : MatDer X (size L) P) (hXY : X ≤ Y)
    (hY : 1 ≤ Y) (hL : L ≤ L') : MatDer Y (size L') P :=
  ⟨hP.1.trans (sizeBound_2 hL),
    hP.2.trans ((Nat.pow_le_pow_left hXY _).trans (Nat.pow_le_pow_right hY (sizeBound_2 hL)))⟩
/-- 证明 d ^ d ≤ n ^ n。 -/ theorem powBoundAux_675 {d n : ℕ} (h : d ≤ n) (hn : 1 ≤ n) : d ^ d ≤ n ^ n :=
  (Nat.pow_le_pow_left h d).trans (Nat.pow_le_pow_right hn h)
end LiftCond
open LiftCond in
/-- 证明条件 LiftCond。 -/ theorem subAux_40 : LiftCond := by
  intro wittVector_117 argumentAux_3 hAux_5 s τ _ _ a X L ℓ m J p ω U hsa hMulLeMulOfNonnegLeftEq_21 hAux_6 hm hX hEval6 hns
  simp only [MvPolyArithCond_2, not_forall, not_not, exists_prop] at hns
  obtain ⟨H, hH0, hHAux_2, hHAux_4⟩ := hns
  by_cases hsub : subst p H = 0
  · obtain ⟨H', hValuePos_6, hdegAux, hcoeff, hHcoeff⟩ := wittVector_117 (Fin s) U p H hH0 hsub
    refine Or.inl fun hno => hno H' hValuePos_6 ⟨hdegAux.trans hHAux_2.1, fun b => ?_⟩ hHcoeff
    obtain ⟨e, he⟩ := hcoeff b
    rw [he]
    exact hHAux_2.2 e
  · obtain ⟨ρ, hρ, het⟩ := hEval6
    obtain ⟨j, hj, H'', hdegAux, hnorm, hEmptyGtFinrank⟩ := argumentAux_3 (Fin s) τ p U ρ ω H het hsub hHAux_4
    refine Or.inr ⟨j, hj, Function.update ρ j H'', fun i => ?_, hEmptyGtFinrank⟩
    have hXY : X ≤ max X ⌈Real.exp (J / m)⌉₊ := le_max_left _ _
    have hY : 1 ≤ max X ⌈Real.exp (J / m)⌉₊ := by omega
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      have hcard : card (Fin s ⊕ U) ≤ a := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
        have := Finset.card_le_univ U
        omega
      have hbound := hAux_5 (Fin s ⊕ U) a ℓ m X J H hcard hMulLeMulOfNonnegLeftEq_21 hm hX hHAux_2
      refine ⟨hdegAux.trans (hHAux_2.1.trans (sizeBound_2 (by omega))), hnorm.trans (le_trans ?_ hbound)⟩
      exact Nat.mul_le_mul_right _ (powBoundAux_675 hHAux_2.1 (sizePos ℓ))
    · rw [Function.update_of_ne hij]
      exact LiftCond.sizeAux_2 (hρ i) hXY hY hAux_6
end Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
end
end

end
