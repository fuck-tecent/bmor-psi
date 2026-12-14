import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Algebra.CharP.Algebra
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point
import Mathlib.Tactic.DeriveFintype
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T11

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Includes material from TauCetiProject/TauCeti f0db0fdb27211d37c49fc67c79c7c23115698d2f.
-- Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
-- Authors include Chris Birkbeck
-- Authors include The Tau Ceti contributors
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Eval
section
section
open PowerSeries
variable {O : Type*} [CommRing O] [UniformSpace O] [IsUniformAddGroup O] [CompleteSpace O]
  [T2Space O] [IsTopologicalRing O] [IsLinearTopology O O]
private noncomputable def evalAt {t : O} (ht : PowerSeries.HasEval t) : PowerSeries O →+* O :=
  PowerSeries.eval₂Hom (φ := RingHom.id O) (by simpa using continuous_id) ht
private theorem coe_evalAt {t : O} (ht : PowerSeries.HasEval t) :
    ⇑(evalAt ht) = eval₂ (RingHom.id O) t :=
  PowerSeries.coe_eval₂Hom (φ := RingHom.id O) _ ht
namespace WeierstrassCurve
variable (W : WeierstrassCurve O)
noncomputable def formalWEval (t : O) : O := eval₂ (RingHom.id O) t W.formalW
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
theorem formalWEval_def (t : O) : W.formalWEval t = eval₂ (RingHom.id O) t W.formalW := (rfl)
noncomputable def formalUEval (t : O) : O := eval₂ (RingHom.id O) t W.formalU
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
theorem formalUEval_def (t : O) : W.formalUEval t = eval₂ (RingHom.id O) t W.formalU := (rfl)
theorem formalWEval_eq_pow_mul_formalUEval {t : O} (ht : PowerSeries.HasEval t) :
    W.formalWEval t = t ^ 3 * W.formalUEval t := by
  have h := congrArg (evalAt ht) W.formalW_eq_X_pow_mul_formalU
  rw [map_mul, map_pow] at h
  simpa [formalWEval, formalUEval, coe_evalAt, PowerSeries.eval₂_X] using h
@[simp]
theorem formalWEval_zero : W.formalWEval 0 = 0 := by
  simp [W.formalWEval_eq_pow_mul_formalUEval PowerSeries.HasEval.zero]
theorem formalWEval_mem {I : Ideal O} {k : ℕ} {t : O} (ht : PowerSeries.HasEval t)
    (htk : t ∈ I ^ k) : W.formalWEval t ∈ I ^ k := by
  rw [W.formalWEval_eq_pow_mul_formalUEval ht]
  exact Ideal.mul_mem_right _ _ (by rw [pow_succ]; exact Ideal.mul_mem_left _ _ htk)
theorem formalUEval_sub_one_mem {I : Ideal O} (hI : IsAdic I) {k : ℕ} {t : O}
    (ht : PowerSeries.HasEval t) (htk : t ∈ I ^ k) : W.formalUEval t - 1 ∈ I ^ k := by
  have key := MvPowerSeries.eval₂_mem_pow (φ := RingHom.id O) (by simpa using continuous_id)
    (PowerSeries.hasEval ht) hI (fun _ ↦ htk) (W.formalU - 1) (by
      rw [← PowerSeries.constantCoeff_eq]
      simp [W.constantCoeff_formalU])
  have hsplit : eval₂ (RingHom.id O) t (W.formalU - 1) = W.formalUEval t - 1 := by
    have h := map_sub (evalAt ht) W.formalU 1
    rw [map_one] at h
    simpa [formalUEval, coe_evalAt] using h
  rw [← hsplit]
  simpa [eval₂] using key
theorem isUnit_formalUEval {t : O} (ht : PowerSeries.HasEval t) :
    IsUnit (W.formalUEval t) := by
  have hU : IsUnit W.formalU := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    simp [W.constantCoeff_formalU])
  simpa only [coe_evalAt, ← W.formalUEval_def] using hU.map (evalAt ht)
omit [IsTopologicalRing O] in
theorem isUnit_thirdRootDenom [NonarchimedeanRing O] {l : O}
    (hl : IsTopologicallyNilpotent l) :
    IsUnit (1 + W.a₂ * l + W.a₄ * l ^ 2 + W.a₆ * l ^ 3) := by
  have hfac : W.a₂ * l + W.a₄ * l ^ 2 + W.a₆ * l ^ 3 =
      l * (W.a₂ + W.a₄ * l + W.a₆ * l ^ 2) := by ring
  have h := (hl.mul_right (W.a₂ + W.a₄ * l + W.a₆ * l ^ 2)).isUnit_one_add
  rw [← hfac] at h
  simpa [add_assoc] using h
noncomputable def formalInverseDenomEval (t : O) : O :=
  eval₂ (RingHom.id O) t W.formalInverseDenom
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
theorem formalInverseDenomEval_def (t : O) :
    W.formalInverseDenomEval t = eval₂ (RingHom.id O) t W.formalInverseDenom := (rfl)
noncomputable def formalInverseDenomInvEval (t : O) : O :=
  eval₂ (RingHom.id O) t (PowerSeries.invOfUnit W.formalInverseDenom 1)
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
theorem formalInverseDenomInvEval_def (t : O) : W.formalInverseDenomInvEval t =
    eval₂ (RingHom.id O) t (PowerSeries.invOfUnit W.formalInverseDenom 1) := (rfl)
noncomputable def formalInverseEval (t : O) : O := eval₂ (RingHom.id O) t W.formalInverse
omit [IsUniformAddGroup O] [CompleteSpace O] [T2Space O] [IsTopologicalRing O]
  [IsLinearTopology O O] in
theorem formalInverseEval_def (t : O) :
    W.formalInverseEval t = eval₂ (RingHom.id O) t W.formalInverse := (rfl)
theorem formalInverseDenomEval_mul_inv {t : O} (ht : PowerSeries.HasEval t) :
    W.formalInverseDenomEval t * W.formalInverseDenomInvEval t = 1 := by
  have h := congrArg (evalAt ht) W.mul_invOfUnit_formalInverseDenom
  rw [map_mul, map_one] at h
  simpa [formalInverseDenomEval, formalInverseDenomInvEval, coe_evalAt] using h
theorem isUnit_formalInverseDenomEval {t : O} (ht : PowerSeries.HasEval t) :
    IsUnit (W.formalInverseDenomEval t) :=
  IsUnit.of_mul_eq_one _ (W.formalInverseDenomEval_mul_inv ht)
theorem isUnit_formalInverseDenomInvEval {t : O} (ht : PowerSeries.HasEval t) :
    IsUnit (W.formalInverseDenomInvEval t) :=
  IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact W.formalInverseDenomEval_mul_inv ht)
theorem formalInverseDenomEval_eq {t : O} (ht : PowerSeries.HasEval t) :
    W.formalInverseDenomEval t = 1 - W.a₁ * t - W.a₃ * W.formalWEval t := by
  have h := congrArg (evalAt ht) W.formalInverseDenom_def
  rw [map_sub, map_sub, map_one, map_mul, map_mul] at h
  simpa [formalInverseDenomEval, formalWEval, coe_evalAt, PowerSeries.eval₂_C,
    PowerSeries.eval₂_X] using h
theorem formalInverseEval_eq {t : O} (ht : PowerSeries.HasEval t) :
    W.formalInverseEval t = -(t * W.formalInverseDenomInvEval t) := by
  have h := congrArg (evalAt ht) W.formalInverse_def
  rw [map_neg, map_mul] at h
  simpa [formalInverseEval, formalInverseDenomInvEval, coe_evalAt, PowerSeries.eval₂_X] using h
theorem formalInverseEval_mul_formalInverseDenomEval {t : O} (ht : PowerSeries.HasEval t) :
    W.formalInverseEval t * W.formalInverseDenomEval t = -t := by
  rw [W.formalInverseEval_eq ht, neg_mul, mul_assoc, mul_comm (W.formalInverseDenomInvEval t),
    W.formalInverseDenomEval_mul_inv ht, mul_one]
theorem formalInverseEval_mem {I : Ideal O} {k : ℕ} {t : O} (ht : PowerSeries.HasEval t)
    (htk : t ∈ I ^ k) : W.formalInverseEval t ∈ I ^ k := by
  rw [W.formalInverseEval_eq ht]
  exact neg_mem (Ideal.mul_mem_right _ _ htk)
theorem formalWEval_wEquation {t : O} (ht : PowerSeries.HasEval t) :
    W.formalWEval t = wEquationRHS W t (W.formalWEval t) := by
  have h := congrArg (evalAt ht) W.formalW_wEquation
  rw [wEquationRHS_powerSeries] at h
  simp only [map_add, map_mul, map_pow] at h
  simpa [formalWEval, wEquationRHS_def, coe_evalAt, PowerSeries.eval₂_C,
    PowerSeries.eval₂_X] using h
theorem eq_formalWEval_of_wEquation {I : Ideal O} (hI : IsAdic I) {t s : O} (ht : t ∈ I)
    (hs : s ∈ I) (h : s = wEquationRHS W t s) : s = W.formalWEval t := by
  have : NonarchimedeanRing O := hI ▸ I.nonarchimedean
  have hE : PowerSeries.HasEval t := hI.isTopologicallyNilpotent_of_mem ht
  set w := W.formalWEval t with hw_def
  have hw : w = wEquationRHS W t w := W.formalWEval_wEquation hE
  have hwI : w ∈ I := by simpa using W.formalWEval_mem (k := 1) hE (by simpa using ht)
  set c := W.a₁ * t + W.a₂ * t ^ 2 + W.a₃ * (s + w) + W.a₄ * (t * (s + w)) +
    W.a₆ * (s ^ 2 + s * w + w ^ 2) with hc_def
  have hsw : s + w ∈ I := add_mem hs hwI
  have hcI : c ∈ I := by
    refine add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_left _ _ ht)
      (Ideal.mul_mem_left _ _ ?_)) (Ideal.mul_mem_left _ _ hsw))
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hsw))) (Ideal.mul_mem_left _ _ ?_)
    · rw [sq]; exact Ideal.mul_mem_left _ _ ht
    · exact add_mem (add_mem (by rw [sq]; exact Ideal.mul_mem_left _ _ hs)
        (Ideal.mul_mem_left _ _ hwI)) (by rw [sq]; exact Ideal.mul_mem_left _ _ hwI)
  have hzero : (1 - c) * (s - w) = 0 := by
    rw [wEquationRHS_def] at h hw
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h hw
    rw [hc_def]
    linear_combination h - hw
  exact sub_eq_zero.mp
    (((hI.isTopologicallyNilpotent_of_mem hcI).isUnit_one_sub.mul_right_eq_zero).mp hzero)
theorem formalWEval_ne_zero {t : O} (ht : PowerSeries.HasEval t) (ht0 : t ^ 3 ≠ 0) :
    W.formalWEval t ≠ 0 := by
  rw [W.formalWEval_eq_pow_mul_formalUEval ht]
  exact fun h ↦ ht0 ((W.isUnit_formalUEval ht).mul_left_eq_zero.mp h)
theorem algebraMap_formalWEval_ne_zero {S : Type*} [Semiring S] [NoZeroDivisors S]
    [Algebra O S] {t : O} (ht : PowerSeries.HasEval t)
    (ht0 : algebraMap O S t ≠ 0) : algebraMap O S (W.formalWEval t) ≠ 0 := by
  rw [W.formalWEval_eq_pow_mul_formalUEval ht, map_mul, map_pow]
  exact fun h ↦ pow_ne_zero 3 ht0
    (((W.isUnit_formalUEval ht).map (algebraMap O S)).mul_left_eq_zero.mp h)
theorem formalInverseEval_ne_zero {t : O} (ht : PowerSeries.HasEval t) (ht0 : t ≠ 0) :
    W.formalInverseEval t ≠ 0 := by
  rw [W.formalInverseEval_eq ht, neg_ne_zero]
  exact fun h ↦ ht0 ((W.isUnit_formalInverseDenomInvEval ht).mul_left_eq_zero.mp h)
theorem hasEval_formalInverseEval {t : O} (ht : PowerSeries.HasEval t) :
    PowerSeries.HasEval (W.formalInverseEval t) := by
  rw [W.formalInverseEval_eq ht, ← mul_neg]
  exact ht.mul_right _
private theorem aeval_formalInverse {t : O} (hE : PowerSeries.HasEval t) :
    PowerSeries.aeval hE W.formalInverse = W.formalInverseEval t := by
  have hcoe : ∀ f : PowerSeries O, PowerSeries.aeval hE f = eval₂ (RingHom.id O) t f :=
    congrFun (PowerSeries.coe_aeval hE)
  rw [hcoe, ← W.formalInverseEval_def]
theorem formalWEval_formalInverseEval {t : O} (hE : PowerSeries.HasEval t) :
    W.formalWEval (W.formalInverseEval t) =
      -(W.formalWEval t * W.formalInverseDenomInvEval t) := by
  have hcoe : ∀ f : PowerSeries O, PowerSeries.aeval hE f = eval₂ (RingHom.id O) t f :=
    congrFun (PowerSeries.coe_aeval hE)
  have hV' : PowerSeries.HasEval (PowerSeries.aeval hE W.formalInverse) :=
    W.aeval_formalInverse hE ▸ W.hasEval_formalInverseEval hE
  have h := PowerSeries.aeval_subst W.hasSubst_formalInverse
    (PowerSeries.continuous_aeval hE) hV' W.formalW
  rw [W.subst_formalInverse_formalW, map_neg, map_mul,
    congrFun (PowerSeries.coe_aeval hV') W.formalW, W.aeval_formalInverse hE] at h
  simpa [hcoe, formalWEval, formalInverseEval, formalInverseDenomInvEval] using h.symm
theorem algebraMap_formalInverseEval_div_algebraMap_formalWEval_formalInverseEval
    {K : Type*} [Field K] [Algebra O K] {t : O} (hE : PowerSeries.HasEval t) :
    algebraMap O K (W.formalInverseEval t) /
        algebraMap O K (W.formalWEval (W.formalInverseEval t)) =
      algebraMap O K t / algebraMap O K (W.formalWEval t) := by
  have hiota := congrArg (algebraMap O K) (W.formalInverseEval_eq hE)
  have hwiota := congrArg (algebraMap O K) (W.formalWEval_formalInverseEval hE)
  simp only [map_neg, map_mul] at hiota hwiota
  by_cases hWt : algebraMap O K (W.formalWEval t) = 0
  · simp [hwiota, hWt]
  have hU0 : algebraMap O K (W.formalInverseDenomInvEval t) ≠ 0 :=
    ((W.isUnit_formalInverseDenomInvEval hE).map (algebraMap O K)).ne_zero
  rw [hiota, hwiota]
  field_simp
theorem neg_one_div_algebraMap_formalWEval_formalInverseEval {K : Type*} [Field K] [Algebra O K]
    {t : O} (hE : PowerSeries.HasEval t) :
    -1 / algebraMap O K (W.formalWEval (W.formalInverseEval t)) =
      (1 - (W.baseChange K).a₁ * algebraMap O K t -
          (W.baseChange K).a₃ * algebraMap O K (W.formalWEval t)) /
        algebraMap O K (W.formalWEval t) := by
  have hwiota := congrArg (algebraMap O K) (W.formalWEval_formalInverseEval hE)
  simp only [map_neg, map_mul] at hwiota
  by_cases hWt : algebraMap O K (W.formalWEval t) = 0
  · simp [hwiota, hWt]
  have hU0 : algebraMap O K (W.formalInverseDenomInvEval t) ≠ 0 :=
    ((W.isUnit_formalInverseDenomInvEval hE).map (algebraMap O K)).ne_zero
  have hDU := congrArg (algebraMap O K) (W.formalInverseDenomEval_mul_inv hE)
  have hD := congrArg (algebraMap O K) (W.formalInverseDenomEval_eq hE)
  simp only [map_mul, map_sub, map_one] at hDU hD
  have hUD : algebraMap O K (W.formalInverseDenomInvEval t) *
      (1 - algebraMap O K W.a₁ * algebraMap O K t -
        algebraMap O K W.a₃ * algebraMap O K (W.formalWEval t)) = 1 := by
    rw [← hD, mul_comm]; exact hDU
  simp only [baseChange, map_a₁, map_a₃]
  rw [hwiota, div_neg, neg_div, neg_neg, div_eq_div_iff (mul_ne_zero hWt hU0) hWt]
  linear_combination -algebraMap O K (W.formalWEval t) * hUD
theorem formalInverseEval_formalInverseEval {t : O} (hE : PowerSeries.HasEval t) :
    W.formalInverseEval (W.formalInverseEval t) = t := by
  have hcoe : ∀ f : PowerSeries O, PowerSeries.aeval hE f = eval₂ (RingHom.id O) t f :=
    congrFun (PowerSeries.coe_aeval hE)
  have hV' : PowerSeries.HasEval (PowerSeries.aeval hE W.formalInverse) :=
    W.aeval_formalInverse hE ▸ W.hasEval_formalInverseEval hE
  have h := PowerSeries.aeval_subst W.hasSubst_formalInverse
    (PowerSeries.continuous_aeval hE) hV' W.formalInverse
  rw [W.subst_formalInverse_self,
    congrFun (PowerSeries.coe_aeval hV') W.formalInverse, W.aeval_formalInverse hE] at h
  simpa [hcoe, formalInverseEval, PowerSeries.eval₂_X] using h.symm
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.PairSubst
section
section
namespace WeierstrassCurve
open MvPowerSeries
variable {O : Type*} [CommRing O] (W : WeierstrassCurve O)
variable {σ : Type*} {q₁ q₂ : MvPowerSeries σ O}
@[simp]
theorem subst_pair_toMvPowerSeries_inl (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂)
      ((formalW W).toMvPowerSeries (Sum.inl ())) = PowerSeries.subst q₁ (formalW W) := by
  rw [PowerSeries.subst_toMvPowerSeries (hasSubst_pair h₁ h₂), pairSubstitution, Sum.elim_inl]
@[simp]
theorem subst_pair_toMvPowerSeries_inr (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂)
      ((formalW W).toMvPowerSeries (Sum.inr ())) = PowerSeries.subst q₂ (formalW W) := by
  rw [PowerSeries.subst_toMvPowerSeries (hasSubst_pair h₁ h₂), pairSubstitution, Sum.elim_inr]
theorem subst_pair_formalSlope_mul (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂)
        (formalSlope W) * (q₂ - q₁) =
      PowerSeries.subst q₂ (formalW W) - PowerSeries.subst q₁ (formalW W) := by
  have h := congrArg (subst (pairSubstitution q₁ q₂)) (formalSlope_mul_X_add W)
  rw [← coe_substAlgHom (hasSubst_pair h₁ h₂)] at h
  simp only [map_mul, map_add] at h
  simp only [coe_substAlgHom (hasSubst_pair h₁ h₂), subst_pair_toMvPowerSeries_inl W h₁ h₂,
    subst_pair_toMvPowerSeries_inr W h₁ h₂, subst_X (hasSubst_pair h₁ h₂)] at h
  simp only [pairSubstitution, Sum.elim_inl, Sum.elim_inr] at h
  linear_combination h
theorem subst_pair_formalThirdRoot_formalW (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) (formalW W) =
      subst (pairSubstitution q₁ q₂)
          (formalSlope W) *
        subst (pairSubstitution q₁ q₂)
          (formalThirdRoot W) +
        subst (pairSubstitution q₁ q₂)
          (formalIntercept W) := by
  have h := congrArg (substAlgHom (hasSubst_pair h₁ h₂)) (subst_formalThirdRoot_formalW W)
  simp only [map_add, map_mul] at h
  simp only [coe_substAlgHom (hasSubst_pair h₁ h₂)] at h
  rwa [subst_comp_subst_apply (hasSubst_formalThirdRoot W) (hasSubst_pair h₁ h₂)] at h
theorem subst_pair_thirdRootDenom_mul (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    (1 + C W.a₂ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) +
        C W.a₄ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 2 +
        C W.a₆ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 3) *
      subst (pairSubstitution q₁ q₂)
        (invOfUnit (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
      C W.a₆ * formalSlope W ^ 3) 1) = 1 := by
  have h := congrArg (substAlgHom (hasSubst_pair h₁ h₂))
    (mul_invOfUnit (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
      C W.a₆ * formalSlope W ^ 3) 1 (constantCoeff_formalThirdRootDenom W))
  simp only [map_mul, map_add, map_one, map_pow] at h
  simp only [coe_substAlgHom (hasSubst_pair h₁ h₂), subst_C] at h
  exact h
theorem subst_pair_thirdRootDenom_ne_zero [Nontrivial O] (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    (1 + C W.a₂ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) +
        C W.a₄ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 2 +
        C W.a₆ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 3) ≠ 0 := by
  intro h
  have hmul := subst_pair_thirdRootDenom_mul W h₁ h₂
  rw [h, zero_mul] at hmul
  exact zero_ne_one hmul
theorem subst_pair_formalThirdRoot_relation (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    (1 + C W.a₂ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) +
        C W.a₄ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 2 +
        C W.a₆ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 3) *
      (subst (pairSubstitution q₁ q₂)
          (formalThirdRoot W) + q₁ + q₂) =
      -(C W.a₁ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) +
        C W.a₂ *
        subst (pairSubstitution q₁ q₂)
          (formalIntercept W) +
        C W.a₃ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 2 +
        2 * C W.a₄ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) *
          subst (pairSubstitution q₁ q₂)
            (formalIntercept W) +
        3 * C W.a₆ *
        subst (pairSubstitution q₁ q₂)
          (formalSlope W) ^ 2 *
          subst (pairSubstitution q₁ q₂)
            (formalIntercept W)) := by
  have hexp := congrArg (substAlgHom (hasSubst_pair h₁ h₂)) (formalThirdRoot_def W)
  simp only [map_sub, map_neg, map_mul, map_add, map_pow, map_ofNat] at hexp
  simp only [coe_substAlgHom (hasSubst_pair h₁ h₂), subst_X (hasSubst_pair h₁ h₂),
    subst_C] at hexp
  simp only [pairSubstitution, Sum.elim_inl, Sum.elim_inr] at hexp
  have hAd := subst_pair_thirdRootDenom_mul W h₁ h₂
  set Lp :=
    subst (pairSubstitution q₁ q₂)
      (formalSlope W)
  set Np :=
    subst (pairSubstitution q₁ q₂)
      (formalIntercept W)
  set Tp :=
    subst (pairSubstitution q₁ q₂)
      (formalThirdRoot W)
  set dp :=
    subst (pairSubstitution q₁ q₂)
      (invOfUnit (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
      C W.a₆ * formalSlope W ^ 3) 1)
  clear_value Lp Np Tp dp
  linear_combination (1 + C W.a₂ * Lp + C W.a₄ * Lp ^ 2 + C W.a₆ * Lp ^ 3) * hexp -
    (C W.a₁ * Lp + C W.a₂ * Np + C W.a₃ * Lp ^ 2 + 2 * C W.a₄ * Lp * Np +
      3 * C W.a₆ * Lp ^ 2 * Np) * hAd
@[simp]
theorem constantCoeff_subst_pair_formalThirdRoot (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    constantCoeff (subst (pairSubstitution q₁ q₂)
      (formalThirdRoot W)) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_pair h₁ h₂) (by rintro (j | j) <;> simpa)
    (constantCoeff_formalThirdRoot W)
@[simp]
theorem constantCoeff_subst_pair_formalAdd (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    constantCoeff (subst (pairSubstitution q₁ q₂)
      (formalAdd W)) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_pair h₁ h₂) (by rintro (j | j) <;> simpa)
    (constantCoeff_formalAdd W)
theorem subst_pair_formalAdd (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂) (formalAdd W) =
      subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
          (formalInverse W) := by
  rw [formalAdd_def, subst_comp_subst_apply (hasSubst_formalThirdRoot W) (hasSubst_pair h₁ h₂)]
theorem subst_pair_formalW_formalAdd (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalAdd W)) (formalW W) =
      -(subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) (formalW W) *
        subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
          (PowerSeries.invOfUnit (formalInverseDenom W) 1)) := by
  have hT : HasSubst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_subst_pair_formalThirdRoot W h₁ h₂
  have hfam : (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalAdd W)) =
      fun _ : Unit ↦ subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
          (formalInverse W) :=
    funext fun _ ↦ subst_pair_formalAdd W h₁ h₂
  rw [hfam, ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero
    fun _ ↦ constantCoeff_formalInverse W) hT,
    show subst (fun _ : Unit ↦ formalInverse W) (formalW W) =
      PowerSeries.subst (formalInverse W) (formalW W) from rfl,
    subst_formalInverse_formalW, ← coe_substAlgHom hT]
  simp only [map_neg, map_mul]
theorem subst_pair_formalInverseDenom_mul (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
        (formalInverseDenom W) *
        subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
          (PowerSeries.invOfUnit (formalInverseDenom W) 1) = 1 := by
  have hT : HasSubst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_subst_pair_formalThirdRoot W h₁ h₂
  have h := congrArg (substAlgHom hT) (mul_invOfUnit_formalInverseDenom W)
  simp only [map_mul, map_one] at h
  simpa only [coe_substAlgHom hT] using h
theorem subst_pair_formalInverseDenom_eq (h₁ : constantCoeff q₁ = 0)
    (h₂ : constantCoeff q₂ = 0) :
    subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
        (formalInverseDenom W) =
      1 - C W.a₁ * subst (pairSubstitution q₁ q₂) (formalThirdRoot W) -
        C W.a₃ * subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
            (formalW W) := by
  have hT : HasSubst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_subst_pair_formalThirdRoot W h₁ h₂
  rw [formalInverseDenom_def, ← coe_substAlgHom hT]
  simp only [map_sub, map_one, map_mul]
  rw [coe_substAlgHom hT]
  simp only [show (PowerSeries.C : O →+* PowerSeries O) = MvPowerSeries.C from rfl,
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl, subst_C, subst_X hT]
theorem subst_pair_formalAdd_eq (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂) (formalAdd W) =
      -(subst (pairSubstitution q₁ q₂)
          (formalThirdRoot W) *
        subst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W))
          (PowerSeries.invOfUnit (formalInverseDenom W) 1)) := by
  have hT : HasSubst (fun _ : Unit ↦ subst (pairSubstitution q₁ q₂) (formalThirdRoot W)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_subst_pair_formalThirdRoot W h₁ h₂
  rw [subst_pair_formalAdd W h₁ h₂, formalInverse_def, ← coe_substAlgHom hT]
  simp only [map_neg, map_mul]
  rw [coe_substAlgHom hT,
    show (PowerSeries.X : PowerSeries O) = MvPowerSeries.X () from rfl, subst_X hT]
theorem subst_pair_formalIntercept_eq_inl (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂)
        (formalIntercept W) = PowerSeries.subst q₁ (formalW W) -
      subst (pairSubstitution q₁ q₂)
        (formalSlope W) * q₁ := by
  simp [formalIntercept_def, subst_sub (hasSubst_pair h₁ h₂), subst_mul (hasSubst_pair h₁ h₂),
    subst_pair_toMvPowerSeries_inl W h₁ h₂, subst_X (hasSubst_pair h₁ h₂)]
theorem subst_pair_formalIntercept_eq_inr (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    subst (pairSubstitution q₁ q₂)
        (formalIntercept W) = PowerSeries.subst q₂ (formalW W) -
      subst (pairSubstitution q₁ q₂)
        (formalSlope W) * q₂ := by
  linear_combination subst_pair_formalIntercept_eq_inl W h₁ h₂ + subst_pair_formalSlope_mul W h₁ h₂
theorem subst_pair_formalIntercept_mul_sub (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0) :
    q₁ * PowerSeries.subst q₂ (formalW W) - q₂ * PowerSeries.subst q₁ (formalW W) =
      subst (pairSubstitution q₁ q₂)
        (formalIntercept W) * (q₁ - q₂) := by
  linear_combination q₂ * subst_pair_formalIntercept_eq_inl W h₁ h₂ -
    q₁ * subst_pair_formalIntercept_eq_inr W h₁ h₂
theorem subst_pair_formalThirdRoot_ne_zero (h₁ : constantCoeff q₁ = 0) (h₂ : constantCoeff q₂ = 0)
    (hN : subst (pairSubstitution q₁ q₂)
      (formalIntercept W) ≠ 0) :
    subst (pairSubstitution q₁ q₂)
      (formalThirdRoot W) ≠ 0 := by
  intro h
  refine hN ?_
  have honline := subst_pair_formalThirdRoot_formalW W h₁ h₂
  rw [h, show (fun _ : Unit ↦ (0 : MvPowerSeries σ O)) = 0 from rfl,
    subst_zero_of_constantCoeff_zero (constantCoeff_formalW W)] at honline
  linear_combination -honline
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.Universal
section
section
noncomputable section
open scoped Polynomial.Bivariate
namespace WeierstrassCurve
inductive Coeff : Type | A₁ : Coeff | A₂ : Coeff | A₃ : Coeff | A₄ : Coeff | A₆ : Coeff
noncomputable instance : Fintype Coeff := by
  classical
  refine ⟨{.A₁, .A₂, .A₃, .A₄, .A₆}, ?_⟩
  intro i
  cases i <;> simp
def coefficientWeight : Coeff → ℕ
  | .A₁ => 1
  | .A₂ => 2
  | .A₃ => 3
  | .A₄ => 4
  | .A₆ => 6
@[simp] lemma coefficientWeight_A₁ : coefficientWeight .A₁ = 1 := (rfl)
@[simp] lemma coefficientWeight_A₂ : coefficientWeight .A₂ = 2 := (rfl)
@[simp] lemma coefficientWeight_A₃ : coefficientWeight .A₃ = 3 := (rfl)
@[simp] lemma coefficientWeight_A₄ : coefficientWeight .A₄ = 4 := (rfl)
@[simp] lemma coefficientWeight_A₆ : coefficientWeight .A₆ = 6 := (rfl)
namespace Universal
open Coeff
open MvPolynomial (X) in
def curve : Affine (MvPolynomial Coeff ℤ) :=
  { a₁ := X A₁, a₂ := X A₂, a₃ := X A₃, a₄ := X A₄, a₆ := X A₆ }
open MvPolynomial (X) in
@[simp] lemma curve_a₁ : curve.a₁ = X A₁ := (rfl)
open MvPolynomial (X) in
@[simp] lemma curve_a₂ : curve.a₂ = X A₂ := (rfl)
open MvPolynomial (X) in
@[simp] lemma curve_a₃ : curve.a₃ = X A₃ := (rfl)
open MvPolynomial (X) in
@[simp] lemma curve_a₄ : curve.a₄ = X A₄ := (rfl)
open MvPolynomial (X) in
@[simp] lemma curve_a₆ : curve.a₆ = X A₆ := (rfl)
lemma curve_Δ_ne_zero : curve.Δ ≠ 0 :=
  ne_of_apply_ne (MvPolynomial.eval (Coeff.rec 0 0 0 0 1)) <| by simp [Δ, b₂, b₄, b₆, b₈, curve]
abbrev Poly : Type := (MvPolynomial Coeff ℤ)[X][Y]
protected abbrev Ring : Type := curve.CoordinateRing
protected abbrev Field : Type := FractionRing Universal.Ring
def polyToField : Poly →+* Universal.Field :=
  (algebraMap Universal.Ring _).comp <| AdjoinRoot.mk _
@[simp]
lemma polyToField_apply (p : Poly) :
    polyToField p = algebraMap Universal.Ring _ (AdjoinRoot.mk _ p) := (rfl)
lemma polyToField_polynomial : polyToField curve.polynomial = 0 := by
  rw [polyToField_apply, AdjoinRoot.mk_self, map_zero]
lemma algebraMap_field_eq_comp :
    algebraMap (MvPolynomial Coeff ℤ) Universal.Field = polyToField.comp (algebraMap _ _) := (rfl)
lemma algebraMap_ring_eq_comp :
    algebraMap (MvPolynomial Coeff ℤ) Universal.Ring = (AdjoinRoot.mk _).comp (algebraMap _ _) :=
  (rfl)
abbrev pointedCurve : WeierstrassCurve Universal.Field := baseChange curve Universal.Field
@[simp]
lemma pointedCurve_Δ : pointedCurve.Δ = algebraMap _ Universal.Field curve.Δ :=
  map_Δ curve (algebraMap _ Universal.Field)
instance : pointedCurve.IsElliptic where
  isUnit := by
    rw [pointedCurve_Δ]
    exact ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr curve_Δ_ne_zero).isUnit
open Polynomial in
lemma equation_point : pointedCurve.toAffine.Equation (polyToField (C X)) (polyToField Y) := by
  change evalEval (polyToField (C X)) (polyToField Y)
    ((curve.map (algebraMap _ Universal.Field)).toAffine.polynomial) = 0
  have h : (evalEvalRingHom (polyToField (C X)) (polyToField Y)).comp
      (mapRingHom <| mapRingHom (algebraMap _ Universal.Field)) = polyToField := by
    ext <;> simp [polyToField, algebraMap_field_eq_comp, single_eq_monomial]
  have : ∀ p, evalEval (polyToField (C X)) (polyToField Y)
      (p.map (mapRingHom (algebraMap _ Universal.Field))) = polyToField p :=
    fun p ↦ congr($h p)
  rw [Affine.map_polynomial, this, polyToField_polynomial]
def Affine.point : (curve.baseChange Universal.Field).toAffine.Point :=
  .mk equation_point
@[simp]
theorem Affine.point_def : Affine.point = .mk equation_point := (rfl)
def Jacobian.point : Jacobian.Point (curve.baseChange Universal.Field) :=
  Jacobian.Point.fromAffine Affine.point
@[simp]
theorem Jacobian.point_def : Jacobian.point = Jacobian.Point.fromAffine Affine.point := (rfl)
open Polynomial (CC)
lemma pointedCurve_a₁ : pointedCurve.a₁ = polyToField (CC curve.a₁) := (rfl)
lemma pointedCurve_a₂ : pointedCurve.a₂ = polyToField (CC curve.a₂) := (rfl)
lemma pointedCurve_a₃ : pointedCurve.a₃ = polyToField (CC curve.a₃) := (rfl)
lemma pointedCurve_a₄ : pointedCurve.a₄ = polyToField (CC curve.a₄) := (rfl)
lemma pointedCurve_a₆ : pointedCurve.a₆ = polyToField (CC curve.a₆) := (rfl)
abbrev curvePoly : WeierstrassCurve Poly := curve.baseChange Poly
abbrev curveRing : WeierstrassCurve Universal.Ring := curve.baseChange Universal.Ring
@[simp] lemma map_polyToField : curvePoly.map polyToField = pointedCurve :=
  (congrArg (WeierstrassCurve.map curve) algebraMap_field_eq_comp).symm
end Universal
open Universal
variable {R} [CommRing R] (W : WeierstrassCurve R)
def specialize : MvPolynomial Coeff ℤ →+* R :=
  (MvPolynomial.aeval <| Coeff.rec W.a₁ W.a₂ W.a₃ W.a₄ W.a₆).toRingHom
open MvPolynomial (X) in
@[simp]
lemma specialize_X (i : Coeff) :
    W.specialize (X i) = Coeff.rec W.a₁ W.a₂ W.a₃ W.a₄ W.a₆ i := by
  simp [specialize]
@[simp]
lemma map_specialize : Universal.curve.map W.specialize = W := by ext <;> simp
open MvPolynomial in
@[simp]
lemma specialize_map {S : Type*} [CommRing S] (φ : R →+* S) :
    (W.map φ).specialize = φ.comp W.specialize :=
  ringHom_ext (fun n ↦ by rw [eq_intCast C, map_intCast, map_intCast]) fun i ↦ by cases i <;> simp
open MvPolynomial in
@[simp]
lemma Universal.specialize_curve : Universal.curve.specialize = RingHom.id _ :=
  ringHom_ext (fun n ↦ by rw [eq_intCast C, map_intCast, map_intCast]) fun i ↦ by cases i <;> simp
lemma Universal.map_curve_injective :
    Function.Injective fun f : MvPolynomial Coeff ℤ →+* R ↦
      WeierstrassCurve.map Universal.curve f :=
  fun f g h ↦ by simpa using congrArg specialize h
@[simp]
lemma specialize_Δ : W.specialize Universal.curve.Δ = W.Δ := by
  simp only [← map_Δ, map_specialize]
@[simp]
lemma specialize_c₄ : W.specialize Universal.curve.c₄ = W.c₄ := by
  simp only [← map_c₄, map_specialize]
@[simp]
lemma specialize_c₆ : W.specialize Universal.curve.c₆ = W.c₆ := by
  simp only [← map_c₆, map_specialize]
open MvPolynomial in
theorem specialize_mk_smul (u : Rˣ) (f : MvPolynomial Coeff ℤ) :
    ((⟨u, 0, 0, 0⟩ : VariableChange R) • W).specialize f =
      aeval (fun i ↦ ↑u⁻¹ ^ coefficientWeight i * W.specialize (X i)) f := by
  refine congrFun (congrArg DFunLike.coe (ringHom_ext (fun n ↦ ?_) fun i ↦ ?_)) f
  · rw [eq_intCast C, map_intCast, map_intCast]
  · cases i <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆]
namespace Universal
variable (x y : R)
open Polynomial (eval₂RingHom) in
def polyEval : Poly →+* R := eval₂RingHom (eval₂RingHom W.specialize x) y
open Polynomial in
@[simp]
lemma polyEval_apply (p : Poly) :
    polyEval W x y p = (p.map <| mapRingHom W.specialize).evalEval x y :=
  eval₂_eval₂RingHom_apply _ _ _ _
variable {W x y} (eqn : Affine.Equation W x y)
open Polynomial in
def ringEval : Universal.Ring →+* R :=
  AdjoinRoot.lift (eval₂RingHom W.specialize x) y <| by
    simp_rw [← coe_eval₂RingHom, eval₂RingHom_eval₂RingHom, RingHom.comp_apply, coe_mapRingHom]
    rwa [← Affine.map_polynomial, map_specialize]
@[simp]
lemma ringEval_mk (p : Poly) : ringEval eqn (AdjoinRoot.mk _ p) = polyEval W x y p :=
  AdjoinRoot.lift_mk _ p
@[simp]
lemma ringEval_comp_mk : (ringEval eqn).comp (AdjoinRoot.mk _) = polyEval W x y :=
  RingHom.ext (ringEval_mk eqn)
@[simp]
lemma ringEval_of_X : ringEval eqn (AdjoinRoot.of _ Polynomial.X) = x := by
  rw [← AdjoinRoot.mk_C, ringEval_mk, polyEval_apply]
  simp [Polynomial.evalEval]
@[simp]
lemma ringEval_root : ringEval eqn (AdjoinRoot.root _) = y := by
  rw [← AdjoinRoot.mk_X, ringEval_mk, polyEval_apply]
  simp [Polynomial.evalEval]
@[simp]
lemma polyEval_comp_eq_specialize : (polyEval W x y).comp (algebraMap _ _) = W.specialize := by
  ext <;> simp [polyEval, Polynomial.single_eq_monomial]
@[simp]
lemma ringEval_comp_eq_specialize : (ringEval eqn).comp (algebraMap _ _) = W.specialize := by
  rw [algebraMap_ring_eq_comp, ← RingHom.comp_assoc, ringEval_comp_mk, polyEval_comp_eq_specialize]
instance : CharZero Universal.Ring :=
  RingHom.charZero (ringEval (equation_cusp_one_one ℤ))
@[simp]
lemma map_ringEval : curveRing.map (ringEval eqn) = W := by
  simp only [baseChange, map_map, ringEval_comp_eq_specialize, map_specialize]
end Universal
namespace Universal
abbrev EllipticRing : Type := Localization.Away curve.Δ
instance : IsDomain EllipticRing := Localization.Away.isDomain curve_Δ_ne_zero
abbrev ellipticCurve : WeierstrassCurve EllipticRing := curve.baseChange EllipticRing
@[simp]
lemma ellipticCurve_Δ : ellipticCurve.Δ = algebraMap _ EllipticRing curve.Δ := by
  simp only [baseChange, map_Δ]
instance : ellipticCurve.IsElliptic where
  isUnit := ellipticCurve_Δ ▸ IsLocalization.Away.algebraMap_isUnit _
open MvPolynomial (X) in
lemma EllipticRing.ringHom_ext {S : Type*} [Semiring S] {f g : EllipticRing →+* S}
    (h : ∀ i, f (algebraMap (MvPolynomial Coeff ℤ) EllipticRing (X i)) =
      g (algebraMap (MvPolynomial Coeff ℤ) EllipticRing (X i))) : f = g :=
  IsLocalization.ringHom_ext (.powers curve.Δ) <|
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i ↦ by
      simpa only [RingHom.comp_apply] using h i
end Universal
section SpecializeElliptic
variable [W.IsElliptic]
def specializeElliptic : Universal.EllipticRing →+* R :=
  IsLocalization.Away.lift Universal.curve.Δ (g := W.specialize) <| by
    simpa only [specialize_Δ] using W.isUnit_Δ
@[simp]
lemma specializeElliptic_comp_algebraMap :
    W.specializeElliptic.comp (algebraMap _ _) = W.specialize :=
  IsLocalization.Away.lift_comp ..
@[simp]
lemma specializeElliptic_algebraMap (p : MvPolynomial Coeff ℤ) :
    W.specializeElliptic (algebraMap _ _ p) = W.specialize p :=
  IsLocalization.Away.lift_eq ..
@[simp]
lemma map_specializeElliptic : Universal.ellipticCurve.map W.specializeElliptic = W := by
  simp only [baseChange, map_map, specializeElliptic_comp_algebraMap, map_specialize]
@[simp]
lemma specializeElliptic_map_ellipticCurve (f : Universal.EllipticRing →+* R) :
    (Universal.ellipticCurve.map f).specializeElliptic = f := by
  apply Universal.EllipticRing.ringHom_ext
  intro i
  cases i <;> simp
lemma specializeElliptic_map {S : Type*} [CommRing S] (f : R →+* S) :
    (W.map f).specializeElliptic = f.comp W.specializeElliptic := by
  simpa only [← map_map, map_specializeElliptic] using
    specializeElliptic_map_ellipticCurve (f.comp W.specializeElliptic)
@[simp]
lemma specializeElliptic_ellipticCurve :
    Universal.ellipticCurve.specializeElliptic = RingHom.id _ := by
  simpa only [map_id] using specializeElliptic_map_ellipticCurve (RingHom.id Universal.EllipticRing)
end SpecializeElliptic
section Universe
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
theorem exists_map_eq_of_isElliptic :
    ∃ (R₀ : Type u) (_ : CommRing R₀) (_ : IsDomain R₀) (_ : IsNoetherianRing R₀)
      (W₀ : WeierstrassCurve R₀) (_ : W₀.IsElliptic) (f : R₀ →+* R), W₀.map f = W :=
  ⟨ULift.{u} Universal.EllipticRing, inferInstance,
    ULift.ringEquiv.toMulEquiv.isDomain Universal.EllipticRing,
    isNoetherianRing_of_ringEquiv Universal.EllipticRing ULift.ringEquiv.symm,
    Universal.ellipticCurve.map ULift.ringEquiv.symm.toRingHom, inferInstance,
    W.specializeElliptic.comp ULift.ringEquiv.toRingHom, by
      rw [map_map, RingHom.comp_assoc, RingEquiv.toRingHom_comp_symm_toRingHom, RingHom.comp_id,
        map_specializeElliptic]⟩
variable (C : VariableChange R)
theorem exists_map_eq_and_map_eq_of_isElliptic :
    ∃ (R₁ : Type u) (_ : CommRing R₁) (_ : IsDomain R₁) (_ : IsNoetherianRing R₁)
      (W₁ : WeierstrassCurve R₁) (_ : W₁.IsElliptic) (C₁ : VariableChange R₁) (g : R₁ →+* R),
      W₁.map g = W ∧ C₁.map g = C := by
  obtain ⟨R₀, _, _, _, W₀, _, f, rfl⟩ := W.exists_map_eq_of_isElliptic
  set x : MvPolynomial (Fin 4) R₀ := MvPolynomial.X 0
  have : IsDomain (Localization.Away x) := Localization.Away.isDomain (MvPolynomial.X_ne_zero 0)
  set φ : MvPolynomial (Fin 4) R₀ →+* R :=
    MvPolynomial.eval₂Hom f ![(C.u : R), C.r, C.s, C.t]
  have hφ : IsUnit (φ x) := by simp [φ, x]
  refine ⟨Localization.Away x, inferInstance, inferInstance, inferInstance,
    W₀.map (algebraMap R₀ (Localization.Away x)), inferInstance,
    ⟨(IsLocalization.Away.algebraMap_isUnit x).unit,
      algebraMap (MvPolynomial (Fin 4) R₀) _ (.X 1), algebraMap (MvPolynomial (Fin 4) R₀) _ (.X 2),
      algebraMap (MvPolynomial (Fin 4) R₀) _ (.X 3)⟩,
    IsLocalization.Away.lift x hφ, ?_, ?_⟩
  · rw [map_map]
    congr 1
    ext r
    simp [IsScalarTower.algebraMap_apply R₀ (MvPolynomial (Fin 4) R₀) (Localization.Away x), φ]
  · ext <;> simp [VariableChange.map, φ, x]
end Universe
end WeierstrassCurve
end
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Inverse
section
section
namespace WeierstrassCurve
open MvPowerSeries
variable {O : Type*} [CommRing O] (W : WeierstrassCurve O)
theorem hasSubst_invPair :
    HasSubst (Sum.elim X (fun _ ↦ formalInverse W) : Unit ⊕ Unit → MvPowerSeries Unit O) :=
  hasSubst_pair (constantCoeff_X ()) (constantCoeff_formalInverse W)
private theorem invPair_eq :
    (Sum.elim X (fun _ ↦ formalInverse W) : Unit ⊕ Unit → MvPowerSeries Unit O) =
      pairSubstitution (X () : MvPowerSeries Unit O) (formalInverse W) :=
  funext fun j ↦ by rcases j with j | j <;> rfl
private theorem constantCoeff_subst_invPair_formalThirdRoot :
    constantCoeff (subst (Sum.elim X (fun _ ↦ formalInverse W) :
      Unit ⊕ Unit → MvPowerSeries Unit O) (formalThirdRoot W)) = 0 := by
  rw [invPair_eq]
  exact constantCoeff_subst_pair_formalThirdRoot W (constantCoeff_X ())
    (constantCoeff_formalInverse W)
private theorem subst_invPair_formalIntercept_mul :
    subst (Sum.elim X (fun _ ↦ formalInverse W) : Unit ⊕ Unit → MvPowerSeries Unit O)
        (formalIntercept W) * (formalInverse W - X ()) = 0 := by
  have hi₁ := subst_pair_formalIntercept_eq_inl W (constantCoeff_X ())
    (constantCoeff_formalInverse W)
  have hi₂ := subst_pair_formalIntercept_eq_inr W (constantCoeff_X ())
    (constantCoeff_formalInverse W)
  rw [← invPair_eq,
    show PowerSeries.subst (X () : MvPowerSeries Unit O) (formalW W) = formalW W from
      PowerSeries.X_subst (formalW W)] at hi₁
  rw [← invPair_eq, subst_formalInverse_formalW W] at hi₂
  have hd : formalInverse W = -(X () * PowerSeries.invOfUnit (formalInverseDenom W) 1) :=
    formalInverse_def W
  linear_combination formalInverse W * hi₁ - X () * hi₂ + formalW W * hd
private theorem formalInverse_ne_X (h2 : (2 : O) ≠ 0) : formalInverse W ≠ X () := by
  intro h
  have h1 : PowerSeries.coeff 1 (formalInverse W) = PowerSeries.coeff 1 PowerSeries.X :=
    congrArg (PowerSeries.coeff 1) h
  rw [formalInverse_def, map_neg, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit,
    PowerSeries.coeff_one_X] at h1
  simp only [inv_one, Units.val_one] at h1
  exact h2 (by linear_combination -h1)
section Domain
variable [IsDomain O]
private theorem subst_invPair_formalIntercept (hne : formalInverse W ≠ X ()) :
    subst (Sum.elim X (fun _ ↦ formalInverse W) : Unit ⊕ Unit → MvPowerSeries Unit O)
      (formalIntercept W) = 0 :=
  (mul_eq_zero.mp (subst_invPair_formalIntercept_mul W)).resolve_right (sub_ne_zero.mpr hne)
omit [IsDomain O] in
private theorem invPair_vieta_cofactor_absurd (h2 : (2 : O) ≠ 0)
    {Lp Tp : MvPowerSeries Unit O} (hTc : constantCoeff Tp = 0)
    (hslope : Lp * (formalInverse W - X ()) =
      -(formalW W * PowerSeries.invOfUnit (formalInverseDenom W) 1) - formalW W)
    (hrel : (1 + C W.a₂ * Lp + C W.a₄ * Lp ^ 2 + C W.a₆ * Lp ^ 3) *
        (Tp + X () + formalInverse W) =
      -(C W.a₁ * Lp + C W.a₂ * 0 + C W.a₃ * Lp ^ 2 + 2 * C W.a₄ * Lp * 0 +
        3 * C W.a₆ * Lp ^ 2 * 0))
    (hbranch : Lp - Tp ^ 2 - C W.a₁ * Lp * Tp - C W.a₂ * Lp * Tp ^ 2 - C W.a₃ * Lp ^ 2 * Tp -
      C W.a₄ * Lp ^ 2 * Tp ^ 2 - C W.a₆ * Lp ^ 3 * Tp ^ 2 = 0) : False := by
  set d := PowerSeries.invOfUnit (formalInverseDenom W) 1 with hddef
  have hd : formalInverse W = -(X () * d) := formalInverse_def W
  have hcontr : formalW W * (d + 1) =
      (1 + C W.a₂ * Lp + C W.a₄ * Lp ^ 2 + C W.a₆ * Lp ^ 3) * Tp *
        (X () + formalInverse W) * (formalInverse W - X ()) := by
    linear_combination hslope - (formalInverse W - X ()) * hbranch -
      (formalInverse W - X ()) * Tp * hrel
  have hdvd : (X () : MvPowerSeries Unit O) ^ 4 ∣
      (1 + C W.a₂ * Lp + C W.a₄ * Lp ^ 2 + C W.a₆ * Lp ^ 3) * Tp *
        (X () + formalInverse W) * (formalInverse W - X ()) := by
    have d1 : (X () : MvPowerSeries Unit O) ∣ Tp := PowerSeries.X_dvd_iff.mpr hTc
    have d2 : (X () : MvPowerSeries Unit O) ^ 2 ∣ X () + formalInverse W := by
      have h1d : (X () : MvPowerSeries Unit O) ∣ 1 - d :=
        PowerSeries.X_dvd_iff.mpr (by simp [hddef])
      obtain ⟨c, hc⟩ := h1d
      exact ⟨c, by rw [hd]; linear_combination X () * hc⟩
    have d3 : (X () : MvPowerSeries Unit O) ∣ formalInverse W - X () := ⟨-d - 1, by rw [hd]; ring⟩
    have hsplit : (X () : MvPowerSeries Unit O) ^ 4 = X () * X () ^ 2 * X () := by ring
    rw [hsplit]
    exact mul_dvd_mul (mul_dvd_mul (Dvd.dvd.mul_left d1 _) d2) d3
  have h3 := congrArg (PowerSeries.coeff 3) hcontr
  rw [PowerSeries.X_pow_dvd_iff.mp hdvd 3 (by lia), formalW_eq_X_pow_mul_formalU,
    mul_assoc, PowerSeries.coeff_X_pow_mul'] at h3
  simp only [le_refl, ↓reduceIte, Nat.sub_self] at h3
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_formalU,
    map_add, map_one, one_mul, hddef, PowerSeries.constantCoeff_invOfUnit] at h3
  simp only [inv_one, Units.val_one] at h3
  exact h2 (by linear_combination h3)
private theorem subst_invPair_formalThirdRoot_of_isDomain (h2 : (2 : O) ≠ 0) :
    subst (Sum.elim X (fun _ ↦ formalInverse W) : Unit ⊕ Unit → MvPowerSeries Unit O)
      (formalThirdRoot W) = 0 := by
  have hNp := subst_invPair_formalIntercept W (formalInverse_ne_X W h2)
  have hOL := subst_pair_formalThirdRoot_formalW W (constantCoeff_X ())
    (constantCoeff_formalInverse W)
  have hrel := subst_pair_formalThirdRoot_relation W (constantCoeff_X ())
    (constantCoeff_formalInverse W)
  have hslope := subst_pair_formalSlope_mul W (constantCoeff_X ())
    (constantCoeff_formalInverse W)
  rw [← invPair_eq] at hOL hrel
  rw [← invPair_eq, subst_formalInverse_formalW W,
    show PowerSeries.subst (X () : MvPowerSeries Unit O) (formalW W) = formalW W from
      PowerSeries.X_subst (formalW W)] at hslope
  have hTc := constantCoeff_subst_invPair_formalThirdRoot W
  have hfix := subst_formalW_wEquation W (PowerSeries.HasSubst.of_constantCoeff_zero hTc)
  rw [hNp, add_zero] at hOL
  rw [hNp] at hrel
  have hC : ∀ a : O, algebraMap O (MvPowerSeries Unit O) a = C a := fun _ ↦ rfl
  rw [wEquationRHS_def] at hfix
  simp only [hC] at hfix
  set Lp := subst (Sum.elim X (fun _ ↦ formalInverse W) :
    Unit ⊕ Unit → MvPowerSeries Unit O) (formalSlope W)
  set Tp := subst (Sum.elim X (fun _ ↦ formalInverse W) :
    Unit ⊕ Unit → MvPowerSeries Unit O) (formalThirdRoot W)
  rw [show subst (fun _ : Unit ↦ Tp) (formalW W) = PowerSeries.subst Tp (formalW W) from rfl] at hOL
  set wT := PowerSeries.subst Tp (formalW W)
  have hTP : Tp * (Lp - Tp ^ 2 - C W.a₁ * Lp * Tp - C W.a₂ * Lp * Tp ^ 2 -
      C W.a₃ * Lp ^ 2 * Tp - C W.a₄ * Lp ^ 2 * Tp ^ 2 - C W.a₆ * Lp ^ 3 * Tp ^ 2) = 0 := by
    linear_combination hfix - (1 - C W.a₁ * Tp - C W.a₂ * Tp ^ 2 - C W.a₃ * (Lp * Tp + wT) -
      C W.a₄ * Tp * (Lp * Tp + wT) - C W.a₆ * (Lp ^ 2 * Tp ^ 2 + Lp * Tp * wT + wT ^ 2)) * hOL
  exact (mul_eq_zero.mp hTP).resolve_right
    fun hbranch ↦ invPair_vieta_cofactor_absurd W h2 hTc hslope hrel hbranch
end Domain
@[simp]
theorem subst_invPair_formalThirdRoot :
    subst (Sum.elim X (fun _ ↦ formalInverse W) : Unit ⊕ Unit → MvPowerSeries Unit O)
      (formalThirdRoot W) = 0 := by
  conv_lhs => rw [← W.map_specialize]
  rw [map_formalThirdRoot, map_formalInverse]
  have hfam : (Sum.elim X (fun _ ↦ PowerSeries.map W.specialize (formalInverse Universal.curve)) :
        Unit ⊕ Unit → MvPowerSeries Unit O) =
      fun i ↦ MvPowerSeries.map W.specialize
        (Sum.elim X (fun _ ↦ formalInverse Universal.curve) i) := by
    funext i
    cases i <;> simp [PowerSeries.map]
  rw [hfam, ← MvPowerSeries.map_subst (hasSubst_invPair Universal.curve),
    subst_invPair_formalThirdRoot_of_isDomain Universal.curve two_ne_zero, map_zero]
@[simp]
theorem subst_invPair_formalAdd :
    subst (Sum.elim X (fun _ ↦ formalInverse W) : Unit ⊕ Unit → MvPowerSeries Unit O)
      (formalAdd W) = 0 := by
  rw [formalAdd_def, subst_comp_subst_apply (hasSubst_formalThirdRoot W) (hasSubst_invPair W)]
  have hT : (fun _ : Unit ↦ subst (Sum.elim X (fun _ ↦ formalInverse W) :
        Unit ⊕ Unit → MvPowerSeries Unit O) (formalThirdRoot W)) =
      fun _ : Unit ↦ (0 : MvPowerSeries Unit O) :=
    funext fun _ ↦ subst_invPair_formalThirdRoot W
  rw [hT]
  exact PowerSeries.subst_zero_of_constantCoeff_zero (constantCoeff_formalInverse W)
end WeierstrassCurve
end
end

-- TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.ThirdPoint
section
section
namespace WeierstrassCurve
variable {F : Type*} [Field F] (W : WeierstrassCurve F)
private lemma chord_x_ne {q₁ q₂ w₁ w₂ : F} (hw₁0 : w₁ ≠ 0) (hw₂0 : w₂ ≠ 0)
    (hx : q₁ * w₂ - q₂ * w₁ ≠ 0) : q₁ / w₁ ≠ q₂ / w₂ := by
  intro h
  apply hx
  field_simp at h
  linear_combination h
lemma chord_point_nonsingular {q w : F}
    (hw : w = q ^ 3 + W.a₁ * q * w + W.a₂ * q ^ 2 * w + W.a₃ * w ^ 2 +
      W.a₄ * q * w ^ 2 + W.a₆ * w ^ 3)
    (hw0 : w ≠ 0) (hΔ : W.Δ ≠ 0) :
    W.toAffine.Nonsingular (q / w) (-1 / w) := by
  refine (W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp ?_
  rw [Affine.equation_iff]
  field_simp
  linear_combination hw
private def chordCubic (AA Λ N q : F) : F :=
  -N + AA * q ^ 3 + W.a₃ * N ^ 2 + W.a₆ * N ^ 3 - Λ * q + Λ * W.a₁ * q ^ 2 +
    N * W.a₁ * q + N * W.a₂ * q ^ 2 + W.a₃ * Λ ^ 2 * q ^ 2 + W.a₄ * q * N ^ 2 +
    2 * Λ * N * W.a₃ * q + 2 * Λ * N * W.a₄ * q ^ 2 + 3 * Λ * W.a₆ * q * N ^ 2 +
    3 * N * W.a₆ * Λ ^ 2 * q ^ 2
private lemma chordCubic_eq_zero {AA Λ N q w : F}
    (hAA2 : AA = 1 + W.a₂ * Λ + W.a₄ * Λ ^ 2 + W.a₆ * Λ ^ 3)
    (hw : w = q ^ 3 + W.a₁ * q * w + W.a₂ * q ^ 2 * w + W.a₃ * w ^ 2 +
      W.a₄ * q * w ^ 2 + W.a₆ * w ^ 3)
    (hline : w = Λ * q + N) :
    W.chordCubic AA Λ N q = 0 := by
  simp only [chordCubic]
  linear_combination -hw + (1 + w*(-W.a₃ - N*W.a₆ - W.a₄*q - Λ*W.a₆*q) - N*W.a₃
    - W.a₁*q - W.a₂*q^2 - W.a₆*N^2 - W.a₆*w^2 - Λ*W.a₃*q - Λ*W.a₄*q^2 - N*W.a₄*q
    - W.a₆*Λ^2*q^2 - 2*Λ*N*W.a₆*q) * hline + (q^3) * hAA2
private lemma chord_addX {AA Λ N q₁ q₂ w₁ w₂ T₃ wT : F}
    (hAA2 : AA = 1 + W.a₂ * Λ + W.a₄ * Λ ^ 2 + W.a₆ * Λ ^ 3)
    (hline₁ : w₁ = Λ * q₁ + N) (hline₂ : w₂ = Λ * q₂ + N)
    (hCub₁ : W.chordCubic AA Λ N q₁ = 0) (hCub₂ : W.chordCubic AA Λ N q₂ = 0)
    (hT₃ : AA * (T₃ + q₁ + q₂) =
      -(W.a₁ * Λ + W.a₂ * N + W.a₃ * Λ ^ 2 + 2 * W.a₄ * Λ * N + 3 * W.a₆ * Λ ^ 2 * N))
    (hwT : wT = Λ * T₃ + N) (hA : AA ≠ 0) (hq12 : q₁ - q₂ ≠ 0) (hN0 : N ≠ 0)
    (hw₁0 : w₁ ≠ 0) (hw₂0 : w₂ ≠ 0) (hwT0 : wT ≠ 0) :
    T₃ / wT = W.toAffine.addX (q₁ / w₁) (q₂ / w₂) (Λ / N) := by
  simp only [chordCubic] at hCub₁ hCub₂
  rw [Affine.addX]
  field_simp
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hA) hq12) ?_
  linear_combination (AA^3*(w₂*N^2*q₁^2 - w₁*N^2*q₂^2 + q₁*q₂*w₁*N^2 + q₂*w₁*w₂*Λ^2
    - q₁*q₂*w₂*N^2 - q₁*w₁*w₂*Λ^2 + W.a₂*q₁*w₁*w₂*N^2 - W.a₂*q₂*w₁*w₂*N^2
    + Λ*N*W.a₁*q₂*w₁*w₂ - Λ*N*W.a₁*q₁*w₁*w₂)) * hwT +
  (AA^3*(-N^3*q₂^2 + q₁*q₂*N^3 + N*q₂*w₂*Λ^2 + T₃*q₁*w₂*N^2 + T₃*q₂*w₂*Λ^3 + W.a₂*q₁*w₂*N^3
    - Λ*T₃*N^2*q₂^2 - N*q₁*w₂*Λ^2 - T₃*q₁*w₂*Λ^3 - T₃*q₂*w₂*N^2 - W.a₂*q₂*w₂*N^3
    + Λ*T₃*q₁*q₂*N^2 + Λ*W.a₁*q₂*w₂*N^2 - Λ*W.a₁*q₁*w₂*N^2 + Λ*T₃*W.a₂*q₁*w₂*N^2
    + N*T₃*W.a₁*q₂*w₂*Λ^2 - Λ*T₃*W.a₂*q₂*w₂*N^2 - N*T₃*W.a₁*q₁*w₂*Λ^2)) * hline₁ +
  (AA^3*(N^3*q₁^2 + T₃*q₁*N^3 + W.a₂*q₁*N^4 + q₂*Λ^2*N^2 - N*Λ^3*q₁^2 - T₃*q₂*N^3
    - T₃*Λ^4*q₁^2 - W.a₂*q₂*N^4 - q₁*q₂*N^3 - q₁*Λ^2*N^2 + Λ*W.a₁*q₂*N^3 + Λ*W.a₂*N^3*q₁^2
    + N*T₃*q₂*Λ^3 + N*q₁*q₂*Λ^3 + T₃*q₁*q₂*Λ^4 - Λ*W.a₁*q₁*N^3 - N*T₃*q₁*Λ^3
    - W.a₁*Λ^2*N^2*q₁^2 + 2*Λ*T₃*N^2*q₁^2 + Λ*T₃*W.a₂*q₁*N^3 + T₃*W.a₁*q₂*Λ^2*N^2
    + T₃*W.a₂*Λ^2*N^2*q₁^2 + W.a₁*q₁*q₂*Λ^2*N^2 - Λ*T₃*W.a₂*q₂*N^3 - Λ*W.a₂*q₁*q₂*N^3
    - N*T₃*W.a₁*Λ^3*q₁^2 - T₃*W.a₁*q₁*Λ^2*N^2 - 2*Λ*T₃*q₁*q₂*N^2 + N*T₃*W.a₁*q₁*q₂*Λ^3
    - T₃*W.a₂*q₁*q₂*Λ^2*N^2)) * hline₂ +
  (AA^2*(q₁*N^4 - q₂*N^4 + N*Λ^4*q₂^2 + q₁*Λ^5*q₂^2 + q₂*Λ^3*N^2 - N*Λ^4*q₁^2 - q₁*Λ^3*N^2
    - q₂*Λ^5*q₁^2 - 2*Λ*N^3*q₂^2 + 2*Λ*N^3*q₁^2 + Λ*W.a₂*q₁*N^4 + W.a₁*q₂*Λ^2*N^3
    + W.a₁*Λ^3*N^2*q₂^2 + W.a₂*Λ^2*N^3*q₁^2 - Λ*W.a₂*q₂*N^4 - W.a₁*q₁*Λ^2*N^3
    - W.a₁*Λ^3*N^2*q₁^2 - W.a₂*Λ^2*N^3*q₂^2 - 3*q₁*Λ^2*N^2*q₂^2 + 3*q₂*Λ^2*N^2*q₁^2
    + N*W.a₁*q₁*Λ^4*q₂^2 + W.a₂*q₂*Λ^3*N^2*q₁^2 - N*W.a₁*q₂*Λ^4*q₁^2
    - W.a₂*q₁*Λ^3*N^2*q₂^2)) * hT₃ +
  (AA*(AA*N*Λ^4 + AA*q₂*Λ^5 - 2*AA*Λ*N^3 + AA*W.a₁*Λ^3*N^2 - AA*W.a₂*Λ^2*N^3
    - 3*AA*q₂*Λ^2*N^2 + AA*N*W.a₁*q₂*Λ^4 - AA*W.a₂*q₂*Λ^3*N^2)) * hCub₁ +
  (-N*AA^2*Λ^4 - q₁*AA^2*Λ^5 + 2*Λ*AA^2*N^3 + W.a₂*AA^2*Λ^2*N^3 - W.a₁*AA^2*Λ^3*N^2
    + 3*q₁*AA^2*Λ^2*N^2 + W.a₂*q₁*AA^2*Λ^3*N^2 - N*W.a₁*q₁*AA^2*Λ^4) * hCub₂ +
  (AA^2*(W.a₂*q₁*N^5 + q₂*Λ^2*N^3 - W.a₂*q₂*N^5 - q₁*Λ^2*N^3 + Λ*W.a₁*q₂*N^4
    - Λ*W.a₁*q₁*N^4)) * hAA2
private lemma chord_addY {AA Λ N q₁ q₂ w₁ w₂ T₃ wT : F}
    (hAA2 : AA = 1 + W.a₂ * Λ + W.a₄ * Λ ^ 2 + W.a₆ * Λ ^ 3)
    (hline₁ : w₁ = Λ * q₁ + N) (hline₂ : w₂ = Λ * q₂ + N)
    (hCub₁ : W.chordCubic AA Λ N q₁ = 0) (hCub₂ : W.chordCubic AA Λ N q₂ = 0)
    (hT₃ : AA * (T₃ + q₁ + q₂) =
      -(W.a₁ * Λ + W.a₂ * N + W.a₃ * Λ ^ 2 + 2 * W.a₄ * Λ * N + 3 * W.a₆ * Λ ^ 2 * N))
    (hwT : wT = Λ * T₃ + N) (hA : AA ≠ 0) (hq12 : q₁ - q₂ ≠ 0) (hN0 : N ≠ 0)
    (hw₁0 : w₁ ≠ 0) (hw₂0 : w₂ ≠ 0) (hwT0 : wT ≠ 0) :
    (1 - W.a₁ * T₃ - W.a₃ * wT) / wT =
      W.toAffine.addY (q₁ / w₁) (q₂ / w₂) (-1 / w₁) (Λ / N) := by
  simp only [chordCubic] at hCub₁ hCub₂
  rw [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY]
  field_simp
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hA) hq12) ?_
  linear_combination (AA^3*(q₂*w₂*N^3 - q₁*w₂*N^3 + Λ*w₁*N^2*q₂^2 + W.a₁*w₁*N^3*q₂^2
    + q₁*w₁*w₂*Λ^3 - W.a₁*w₂*N^3*q₁^2 - q₂*w₁*w₂*Λ^3 - 2*Λ*w₂*N^2*q₁^2 + W.a₁*q₁*q₂*w₂*N^3
    - Λ*q₁*q₂*w₁*N^2 - W.a₁*q₁*q₂*w₁*N^3 + 2*Λ*q₁*q₂*w₂*N^2 + Λ*W.a₂*q₂*w₁*w₂*N^2
    + Λ*q₁*w₁*w₂*N^2*W.a₁^2 + W.a₁*W.a₂*q₂*w₁*w₂*N^3 - Λ*W.a₂*q₁*w₁*w₂*N^2
    - Λ*q₂*w₁*w₂*N^2*W.a₁^2 - W.a₁*W.a₂*q₁*w₁*w₂*N^3 - 2*N*W.a₁*q₂*w₁*w₂*Λ^2
    + 2*N*W.a₁*q₁*w₁*w₂*Λ^2)) * hwT +
  (AA^3*(Λ*N^3*q₂^2 + W.a₁*N^4*q₂^2 + q₁*w₂*N^3 - q₂*w₂*N^3 + N*q₁*w₂*Λ^3 + T₃*q₁*w₂*Λ^4
    + T₃*Λ^2*N^2*q₂^2 - Λ*q₁*q₂*N^3 - N*q₂*w₂*Λ^3 - T₃*q₂*w₂*Λ^4 - W.a₁*q₁*q₂*N^4
    + Λ*T₃*W.a₁*N^3*q₂^2 + Λ*W.a₂*q₂*w₂*N^3 + Λ*q₁*w₂*N^3*W.a₁^2 + T₃*W.a₁*q₂*w₂*N^3
    + W.a₁*W.a₂*q₂*w₂*N^4 - Λ*W.a₂*q₁*w₂*N^3 - Λ*q₂*w₂*N^3*W.a₁^2 - T₃*W.a₁*q₁*w₂*N^3
    - T₃*q₁*q₂*Λ^2*N^2 - W.a₁*W.a₂*q₁*w₂*N^4 - 2*W.a₁*q₂*w₂*Λ^2*N^2 + 2*W.a₁*q₁*w₂*Λ^2*N^2
    + T₃*W.a₂*q₂*w₂*Λ^2*N^2 + T₃*q₁*w₂*Λ^2*N^2*W.a₁^2 - Λ*T₃*W.a₁*q₁*q₂*N^3
    - T₃*W.a₂*q₁*w₂*Λ^2*N^2 - T₃*q₂*w₂*Λ^2*N^2*W.a₁^2 - 2*N*T₃*W.a₁*q₂*w₂*Λ^3
    + 2*N*T₃*W.a₁*q₁*w₂*Λ^3 + Λ*T₃*W.a₁*W.a₂*q₂*w₂*N^3
    - Λ*T₃*W.a₁*W.a₂*q₁*w₂*N^3)) * hline₁ +
  (AA^3*(N*Λ^4*q₁^2 + T₃*Λ^5*q₁^2 + q₁*Λ^3*N^2 - Λ*N^3*q₁^2 - W.a₁*N^4*q₁^2 - q₂*Λ^3*N^2
    + Λ*T₃*q₂*N^3 + Λ*W.a₂*q₂*N^4 + Λ*q₁*q₂*N^3 + Λ*q₁*N^4*W.a₁^2 + N*T₃*q₁*Λ^4
    + T₃*W.a₁*q₂*N^4 + W.a₁*W.a₂*q₂*N^5 + W.a₁*q₁*q₂*N^4 + Λ^2*N^3*W.a₁^2*q₁^2
    - Λ*T₃*q₁*N^3 - Λ*W.a₂*q₁*N^4 - Λ*q₂*N^4*W.a₁^2 - N*T₃*q₂*Λ^4 - N*q₁*q₂*Λ^4
    - T₃*W.a₁*q₁*N^4 - T₃*q₁*q₂*Λ^5 - W.a₁*W.a₂*q₁*N^5 - W.a₂*Λ^2*N^3*q₁^2
    - 2*T₃*Λ^2*N^2*q₁^2 - 2*W.a₁*q₂*Λ^2*N^3 + 2*W.a₁*q₁*Λ^2*N^3 + 2*W.a₁*Λ^3*N^2*q₁^2
    + T₃*W.a₂*q₂*Λ^2*N^3 + T₃*q₁*Λ^2*N^3*W.a₁^2 + T₃*Λ^3*N^2*W.a₁^2*q₁^2
    + W.a₂*q₁*q₂*Λ^2*N^3 - Λ*W.a₁*W.a₂*N^4*q₁^2 - T₃*W.a₂*q₁*Λ^2*N^3
    - T₃*W.a₂*Λ^3*N^2*q₁^2 - T₃*q₂*Λ^2*N^3*W.a₁^2 - q₁*q₂*Λ^2*N^3*W.a₁^2
    - 2*Λ*T₃*W.a₁*N^3*q₁^2 - 2*T₃*W.a₁*q₂*Λ^3*N^2 - 2*W.a₁*q₁*q₂*Λ^3*N^2
    + 2*N*T₃*W.a₁*Λ^4*q₁^2 + 2*T₃*W.a₁*q₁*Λ^3*N^2 + 2*T₃*q₁*q₂*Λ^2*N^2
    + Λ*T₃*W.a₁*W.a₂*q₂*N^4 + Λ*W.a₁*W.a₂*q₁*q₂*N^4 + T₃*W.a₂*q₁*q₂*Λ^3*N^2
    - Λ*T₃*W.a₁*W.a₂*q₁*N^4 - T₃*W.a₁*W.a₂*Λ^2*N^3*q₁^2 - T₃*q₁*q₂*Λ^3*N^2*W.a₁^2
    - 2*N*T₃*W.a₁*q₁*q₂*Λ^4 + 2*Λ*T₃*W.a₁*q₁*q₂*N^3 + T₃*W.a₁*W.a₂*q₁*q₂*Λ^2*N^3)) * hline₂ +
  (AA^2*(Λ*q₂*N^4 + N*Λ^5*q₁^2 + W.a₁*q₂*N^5 + q₁*Λ^4*N^2 + q₂*Λ^6*q₁^2 - Λ*q₁*N^4
    - N*Λ^5*q₂^2 - W.a₁*q₁*N^5 - q₁*Λ^6*q₂^2 - q₂*Λ^4*N^2 - 2*Λ^2*N^3*q₁^2 + 2*Λ^2*N^3*q₂^2
    + W.a₂*q₂*Λ^2*N^4 + W.a₂*Λ^3*N^3*q₂^2 + q₁*Λ^2*N^4*W.a₁^2 + Λ^3*N^3*W.a₁^2*q₁^2
    - W.a₂*q₁*Λ^2*N^4 - W.a₂*Λ^3*N^3*q₁^2 - q₂*Λ^2*N^4*W.a₁^2 - Λ^3*N^3*W.a₁^2*q₂^2
    - 3*q₂*Λ^3*N^2*q₁^2 - 2*Λ*W.a₁*N^4*q₁^2 - 2*W.a₁*q₂*Λ^3*N^3 - 2*W.a₁*Λ^4*N^2*q₂^2
    + 2*Λ*W.a₁*N^4*q₂^2 + 2*W.a₁*q₁*Λ^3*N^3 + 2*W.a₁*Λ^4*N^2*q₁^2 + 3*q₁*Λ^3*N^2*q₂^2
    + Λ*W.a₁*W.a₂*q₂*N^5 + W.a₁*W.a₂*Λ^2*N^4*q₂^2 + W.a₂*q₁*Λ^4*N^2*q₂^2
    + q₂*Λ^4*N^2*W.a₁^2*q₁^2 - Λ*W.a₁*W.a₂*q₁*N^5 - W.a₁*W.a₂*Λ^2*N^4*q₁^2
    - W.a₂*q₂*Λ^4*N^2*q₁^2 - q₁*Λ^4*N^2*W.a₁^2*q₂^2 - 3*W.a₁*q₂*Λ^2*N^3*q₁^2
    - 2*N*W.a₁*q₁*Λ^5*q₂^2 + 2*N*W.a₁*q₂*Λ^5*q₁^2 + 3*W.a₁*q₁*Λ^2*N^3*q₂^2
    + W.a₁*W.a₂*q₁*Λ^3*N^3*q₂^2 - W.a₁*W.a₂*q₂*Λ^3*N^3*q₁^2)) * hT₃ +
  (AA*(-AA*N*Λ^5 - AA*q₂*Λ^6 + 2*AA*Λ^2*N^3 + AA*W.a₂*Λ^3*N^3 - AA*Λ^3*N^3*W.a₁^2
    - 2*AA*W.a₁*Λ^4*N^2 + 2*AA*Λ*W.a₁*N^4 + 3*AA*q₂*Λ^3*N^2 + AA*W.a₁*W.a₂*Λ^2*N^4
    + AA*W.a₂*q₂*Λ^4*N^2 - AA*q₂*Λ^4*N^2*W.a₁^2 - 2*AA*N*W.a₁*q₂*Λ^5
    + 3*AA*W.a₁*q₂*Λ^2*N^3 + AA*W.a₁*W.a₂*q₂*Λ^3*N^3)) * hCub₁ +
  (N*AA^2*Λ^5 + q₁*AA^2*Λ^6 - 2*AA^2*Λ^2*N^3 + AA^2*Λ^3*N^3*W.a₁^2 - W.a₂*AA^2*Λ^3*N^3
    - 3*q₁*AA^2*Λ^3*N^2 - 2*Λ*W.a₁*AA^2*N^4 + 2*W.a₁*AA^2*Λ^4*N^2 + q₁*AA^2*Λ^4*N^2*W.a₁^2
    - W.a₁*W.a₂*AA^2*Λ^2*N^4 - W.a₂*q₁*AA^2*Λ^4*N^2 - 3*W.a₁*q₁*AA^2*Λ^2*N^3
    + 2*N*W.a₁*q₁*AA^2*Λ^5 - W.a₁*W.a₂*q₁*AA^2*Λ^3*N^3) * hCub₂ +
  (AA^2*(q₁*Λ^3*N^3 - q₂*Λ^3*N^3 + Λ*W.a₂*q₂*N^5 + Λ*q₁*N^5*W.a₁^2 + W.a₁*W.a₂*q₂*N^6
    - Λ*W.a₂*q₁*N^5 - Λ*q₂*N^5*W.a₁^2 - W.a₁*W.a₂*q₁*N^6 - 2*W.a₁*q₂*Λ^2*N^4
    + 2*W.a₁*q₁*Λ^2*N^4)) * hAA2
variable [DecidableEq F]
private lemma chord_addX_addY {q₁ q₂ w₁ w₂ Λ N T₃ wT : F}
    (hw₁ : w₁ = q₁ ^ 3 + W.a₁ * q₁ * w₁ + W.a₂ * q₁ ^ 2 * w₁ + W.a₃ * w₁ ^ 2 +
      W.a₄ * q₁ * w₁ ^ 2 + W.a₆ * w₁ ^ 3)
    (hw₂ : w₂ = q₂ ^ 3 + W.a₁ * q₂ * w₂ + W.a₂ * q₂ ^ 2 * w₂ + W.a₃ * w₂ ^ 2 +
      W.a₄ * q₂ * w₂ ^ 2 + W.a₆ * w₂ ^ 3)
    (hslope : Λ * (q₂ - q₁) = w₂ - w₁)
    (hN : N = w₁ - Λ * q₁)
    (hT₃ : (1 + W.a₂ * Λ + W.a₄ * Λ ^ 2 + W.a₆ * Λ ^ 3) * (T₃ + q₁ + q₂) =
      -(W.a₁ * Λ + W.a₂ * N + W.a₃ * Λ ^ 2 + 2 * W.a₄ * Λ * N + 3 * W.a₆ * Λ ^ 2 * N))
    (hwT : wT = Λ * T₃ + N)
    (hA : (1 + W.a₂ * Λ + W.a₄ * Λ ^ 2 + W.a₆ * Λ ^ 3) ≠ 0)
    (hw₁0 : w₁ ≠ 0) (hw₂0 : w₂ ≠ 0) (hwT0 : wT ≠ 0)
    (hx : q₁ * w₂ - q₂ * w₁ ≠ 0) :
    T₃ / wT = W.toAffine.addX (q₁ / w₁) (q₂ / w₂)
        (W.toAffine.slope (q₁ / w₁) (q₂ / w₂) (-1 / w₁) (-1 / w₂)) ∧
      (1 - W.a₁ * T₃ - W.a₃ * wT) / wT =
        W.toAffine.addY (q₁ / w₁) (q₂ / w₂) (-1 / w₁)
          (W.toAffine.slope (q₁ / w₁) (q₂ / w₂) (-1 / w₁) (-1 / w₂)) := by
  have hxq := chord_x_ne hw₁0 hw₂0 hx
  have hline₁ : w₁ = Λ * q₁ + N := by linear_combination -hN
  have hline₂ : w₂ = Λ * q₂ + N := by linear_combination -hN - hslope
  have hqw : q₁ * w₂ - q₂ * w₁ = N * (q₁ - q₂) := by
    linear_combination q₁ * hline₂ - q₂ * hline₁
  have hN0 : N ≠ 0 := fun h ↦ hx (by rw [hqw, h, zero_mul])
  have hq12 : q₁ - q₂ ≠ 0 := fun h ↦ hx (by rw [hqw, h, mul_zero])
  have hℓ : W.toAffine.slope (q₁ / w₁) (q₂ / w₂) (-1 / w₁) (-1 / w₂) = Λ / N := by
    rw [Affine.slope_of_X_ne hxq, div_eq_div_iff (sub_ne_zero.mpr hxq) hN0]
    field_simp
    linear_combination (w₂ - Λ * q₂) * hline₁ - w₁ * hline₂ + Λ * q₂ * hline₁
  have hCub₁ := chordCubic_eq_zero W rfl hw₁ hline₁
  have hCub₂ := chordCubic_eq_zero W rfl hw₂ hline₂
  rw [hℓ]
  exact ⟨chord_addX W rfl hline₁ hline₂ hCub₁ hCub₂ hT₃ hwT hA hq12 hN0 hw₁0 hw₂0 hwT0,
    chord_addY W rfl hline₁ hline₂ hCub₁ hCub₂ hT₃ hwT hA hq12 hN0 hw₁0 hw₂0 hwT0⟩
lemma chord_point_add {q₁ q₂ w₁ w₂ Λ N T₃ wT : F}
    (hw₁ : w₁ = q₁ ^ 3 + W.a₁ * q₁ * w₁ + W.a₂ * q₁ ^ 2 * w₁ + W.a₃ * w₁ ^ 2 +
      W.a₄ * q₁ * w₁ ^ 2 + W.a₆ * w₁ ^ 3)
    (hw₂ : w₂ = q₂ ^ 3 + W.a₁ * q₂ * w₂ + W.a₂ * q₂ ^ 2 * w₂ + W.a₃ * w₂ ^ 2 +
      W.a₄ * q₂ * w₂ ^ 2 + W.a₆ * w₂ ^ 3)
    (hslope : Λ * (q₂ - q₁) = w₂ - w₁)
    (hN : N = w₁ - Λ * q₁)
    (hT₃ : (1 + W.a₂ * Λ + W.a₄ * Λ ^ 2 + W.a₆ * Λ ^ 3) * (T₃ + q₁ + q₂) =
      -(W.a₁ * Λ + W.a₂ * N + W.a₃ * Λ ^ 2 + 2 * W.a₄ * Λ * N + 3 * W.a₆ * Λ ^ 2 * N))
    (hwT : wT = Λ * T₃ + N)
    (hA : (1 + W.a₂ * Λ + W.a₄ * Λ ^ 2 + W.a₆ * Λ ^ 3) ≠ 0)
    (hw₁0 : w₁ ≠ 0) (hw₂0 : w₂ ≠ 0) (hwT0 : wT ≠ 0)
    (hx : q₁ * w₂ - q₂ * w₁ ≠ 0)
    (h₁ : W.toAffine.Nonsingular (q₁ / w₁) (-1 / w₁))
    (h₂ : W.toAffine.Nonsingular (q₂ / w₂) (-1 / w₂)) :
    ∃ h₃ : W.toAffine.Nonsingular (T₃ / wT) ((1 - W.a₁ * T₃ - W.a₃ * wT) / wT),
      Affine.Point.some _ _ h₁ + Affine.Point.some _ _ h₂ = Affine.Point.some _ _ h₃ := by
  obtain ⟨hX, hY⟩ := chord_addX_addY W hw₁ hw₂ hslope hN hT₃ hwT hA hw₁0 hw₂0 hwT0 hx
  have hxq := chord_x_ne hw₁0 hw₂0 hx
  have hxy : ¬(q₁ / w₁ = q₂ / w₂ ∧ -1 / w₁ = W.toAffine.negY (q₂ / w₂) (-1 / w₂)) :=
    fun h ↦ hxq h.1
  refine ⟨hX ▸ hY ▸ Affine.nonsingular_add h₁ h₂ hxy, ?_⟩
  rw [Affine.Point.add_some hxy]
  simp only [Affine.Point.some.injEq]
  exact ⟨hX.symm, hY.symm⟩
end WeierstrassCurve
end
end
