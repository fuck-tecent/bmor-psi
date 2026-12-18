import Conjectures.Goldbach.AlreadSumProduct.TangentSpaceHeights2
import Conjectures.Goldbach.AlreadSumProduct.JacobianHeightDescent3
import Conjectures.Goldbach.AlreadSumProduct.GermDepthBounds2
import Conjectures.Goldbach.AlreadSumProduct.GermDepthBounds3
import Conjectures.Goldbach.AlreadSumProduct.JacobianHeightDescent7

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

/-! 比较函数芽的深度与表示所需的规模。按导子个数下降，估计导数矩阵的行空间。把赋值环的整性条件转为特化点的局部界。 -/

/- P.M74743 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
open Arithmetic.submoduleMatrix.NumberFieldSide.SupportTsubTsubApplyTheory (supportCoeffEq supportCoeffBound_2 supportCoeffBound supportCoeffLeNatAbs)
open Fintype (card)
namespace GermCondCond
/-- 用有限和定义 mvPolyAux_103。 -/ def mvPolyAux_103 (s : ℕ) : MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ :=
  -(∑ i, X (some (Sum.inl i)) * X (some (Sum.inr i))) * X none
/-- 化简左端为 1。 -/ theorem supportCoeffEqOne_9 {σ : Type} (i : σ) : supportCoeff (X i : MvPolynomial σ ℤ) = 1 := by
  rw [show (X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl, supportCoeffLeNatAbs]
  rfl
/-- 证明多项式的次数及系数界。 -/ theorem mvPolyAux_733 {N b s : ℕ} (hb : 3 ≤ b) (hs : s ≤ N ^ b) :
    MatDer N b (mvPolyAux_103 s) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_neg, totalDegree_X]
    have : (∑ i, (X (some (Sum.inl i)) * X (some (Sum.inr i)) :
        MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ)).totalDegree ≤ 2 := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]
    omega
  · refine (supportCoeffBound_2 _ _).trans ?_
    rw [supportCoeffEq, supportCoeffEqOne_9, mul_one]
    refine (supportCoeffBound _ _).trans ?_
    refine le_trans ?_ hs
    calc ∑ i : Fin s, supportCoeff (X (some (Sum.inl i)) * X (some (Sum.inr i)) :
          MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ)
        ≤ ∑ _i : Fin s, 1 := Finset.sum_le_sum fun i _ =>
          (supportCoeffBound_2 _ _).trans (by rw [supportCoeffEqOne_9, supportCoeffEqOne_9])
      _ = s := by simp
/-- 化简左端为 -(∑ i, x i * w i) * z。 -/ theorem aevalEqSum_12 {K : Type} [Field K] {s : ℕ} (x w : Fin s → K) (z : K) :
    aeval (fun o : Option (Fin s ⊕ Fin s) => o.elim z (Sum.elim x w)) (mvPolyAux_103 s) =
      -(∑ i, x i * w i) * z := by
  simp [mvPolyAux_103, map_sum]
/-- 估计 L + 2 + dimA a 1 + dimA (a + 2) 1 的上界。 -/ theorem dimBound_17 (a L : ℕ) : L + 2 + dimA a 1 + dimA (a + 2) 1 ≤ L + dimA a 2 := by
  simp only [dimA, pow_one]
  nlinarith
end GermCondCond
open GermCondCond in
/-- 证明条件 GermCondCond。 -/ theorem ltTwoPowSelfBasis : GermCondCond := by
  intro primesCond_5 hPBound_6 _ finrankAux_27 hVal hInv hCompAux_10 pderivAux_13 F _ 𝒢 a X L f v hR hf hvAux
  obtain ⟨hsa, hALeL, hX, hno⟩ := hR
  have hX1 : 1 ≤ X := by omega
  have hpowA : a < 2 ^ a := Nat.lt_two_pow_self
  obtain ⟨Q, -, hNatDegreeLeN_2, hAevalGtElim, hAevalEqZero_3⟩ := hCompAux_10 X L 𝒢.s 𝒢.K 𝒢.T f 𝒢.basis.1 hX hf.2
  set y : Option (Fin 𝒢.s) → 𝒢.K := fun o => o.elim f 𝒢.T
  have hAddEqBy_228 : ∀ o, 𝒢.CoeffEvalH X (L + 1) (y o) := by
    rintro (_ | i)
    · exact primesCond_5 F 𝒢 X L X (L + 1) f hX1 le_rfl (by omega) hf
    · exact (hPBound_6 F 𝒢 X (L + 1) hX).2 i
  have hcard : card (Option (Fin 𝒢.s)) ≤ 2 ^ a := by
    rw [Fintype.card_option, Fintype.card_fin]; omega
  have hw : ∀ o, 𝒢.CoeffEvalH X (L + 1 + dimA a 1) (aeval y (pderiv o Q)) := fun o =>
    finrankAux_27 F 𝒢 a X (L + 1) _ y _ hsa (by omega) hX hcard hAddEqBy_228 (hNatDegreeLeN_2 o)
  have pNat_3 : 𝒢.MidMask a X (L + 1 + dimA a 1) 0 := by
    refine ⟨hsa, by omega, hX, fun H hH hs => hno H hH (sizeAux_2 hX1 le_rfl (sizeBound_2 ?_) hs)⟩
    have := dimBound_17 a L
    rw [dimEqOne]; omega
  have hu0 : 𝒢.z.val (aeval y (pderiv none Q)) ≠ 0 :=
    hVal F 𝒢 a X (L + 1 + dimA a 1) _ pNat_3 (hw none) hAevalEqZero_3
  have hui : 𝒢.CoeffEvalH X (L + 1 + dimA a 1 + 1) (aeval y (pderiv none Q))⁻¹ :=
    hInv F 𝒢 X (L + 1 + dimA a 1) _ hX1 (hw none) fun _ => hu0
  have hvf : v f = -(∑ i, v (𝒢.T i) * aeval y (pderiv (some i) Q)) *
      (aeval y (pderiv none Q))⁻¹ := by
    rw [← pderivAux_13 𝒢.K (Fin 𝒢.s) 𝒢.T f Q v hAevalGtElim, mul_assoc, mul_inv_cancel₀ hAevalEqZero_3, mul_one]
  have hDim_13 : ∀ o : Option (Fin 𝒢.s ⊕ Fin 𝒢.s), 𝒢.CoeffEvalH X (L + 2 + dimA a 1)
      (o.elim (aeval y (pderiv none Q))⁻¹
        (Sum.elim (fun i => v (𝒢.T i)) fun i => aeval y (pderiv (some i) Q))) := by
    rintro (_ | i | i)
    · exact primesCond_5 F 𝒢 X _ X _ _ hX1 le_rfl (by omega) hui
    · exact primesCond_5 F 𝒢 X L X _ _ hX1 le_rfl (by omega) (hvAux i)
    · exact primesCond_5 F 𝒢 X _ X _ _ hX1 le_rfl (by omega) (hw (some i))
  have hcardA : card (Option (Fin 𝒢.s ⊕ Fin 𝒢.s)) ≤ 2 ^ (a + 2) := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ, pow_succ]; omega
  have hsize : 3 ≤ size (L + 2 + dimA a 1) :=
    (show 3 ≤ size 1 by decide).trans (sizeBound_2 (by omega))
  have hSumSupp : 𝒢.s ≤ X ^ size (L + 2 + dimA a 1) :=
    ((szBd3 _).trans (Nat.lt_pow_self (by omega : 1 < X)).le).trans' (by omega)
  have key := finrankAux_27 F 𝒢 (a + 2) X (L + 2 + dimA a 1) _ _ (mvPolyAux_103 𝒢.s) (by omega)
    (by omega) hX hcardA hDim_13 (mvPolyAux_733 hsize hSumSupp)
  rw [aevalEqSum_12, ← hvf] at key
  exact primesCond_5 F 𝒢 X _ X _ _ hX1 le_rfl (dimBound_17 a L) key
end Arithmetic.V.SharpForm
end
end

/- P.M34626 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
open Arithmetic.submoduleMatrix.NumberFieldSide (MatDer supportCoeff)
namespace GermCond_5
/-- 给出代入值的等价表达式。 -/ private theorem aevalEqOptionEquivLeft_8 {σ S : Type} [CommRing S] (y : S) (t : σ → S)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim y t) P =
      (optionEquivLeft ℤ σ P).eval₂ (aeval t : MvPolynomial σ ℤ →ₐ[ℤ] S).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]
/-- 以 supportCoeff P 作为系数的上界。 -/ private theorem supportCoeffBound_15 {σ : Type} (P : MvPolynomial (Option σ) ℤ) (n : ℕ) :
    supportCoeff ((optionEquivLeft ℤ σ P).coeff n) ≤ supportCoeff P := by
  classical
  unfold supportCoeff
  have hc : ∀ m, ((optionEquivLeft ℤ σ P).coeff n).coeff m = P.coeff (m.optionElim n) := by
    intro m
    have := optionEquivLeft_coeff_some_coeff_none ℤ σ (m.optionElim n) P
    rwa [Finsupp.optionElim_apply_none, Finsupp.some_optionElim] at this
  have hinj : Set.InjOn (fun m : σ →₀ ℕ => m.optionElim n)
      ((optionEquivLeft ℤ σ P).coeff n).support := by
    intro m _ m' _ h
    simpa [Finsupp.some_optionElim] using congrArg Finsupp.some h
  calc ∑ m ∈ ((optionEquivLeft ℤ σ P).coeff n).support,
        (((optionEquivLeft ℤ σ P).coeff n).coeff m).natAbs
      = ∑ a ∈ ((optionEquivLeft ℤ σ P).coeff n).support.image (fun m => m.optionElim n),
          (P.coeff a).natAbs := by
        rw [Finset.sum_image hinj]; simp [hc]
    _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro a ha
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha
          exact (mem_support_coeff_optionEquivLeft ℤ).mp hm
        · intros; exact Nat.zero_le _
/-- 证明多项式的次数及系数界。 -/ private theorem optionEquivLeftCoeff_3 {σ : Type} {X b : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (h : MatDer X b P) (n : ℕ) : MatDer X b ((optionEquivLeft ℤ σ P).coeff n) :=
  ⟨by
    by_cases hn : n ≤ P.totalDegree
    · exact (Nat.le_of_add_right_le (totalDegree_coeff_optionEquivLeft_add_le ℤ σ P n hn)).trans h.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [natDegree_optionEquivLeft]; exact (degreeOf_le_totalDegree P none).trans_lt (by omega))]
      simp,
    (supportCoeffBound_15 P n).trans h.2⟩
end GermCond_5
open GermCond_5 in
/-- 证明条件 GermCond_5。 -/ theorem optionEquivLeftInjective : GermCond_5 := by
  intro F _ 𝒢 a X L f hR hf rEqZero hvAux
  obtain ⟨hA, P, hP0, hPs, hPe⟩ := hf
  obtain ⟨-, -, hX, hH⟩ := hR
  set p := optionEquivLeft ℤ (Fin 𝒢.s) P with hp
  have hp0 : p ≠ 0 := by
    intro h; exact hP0 ((optionEquivLeft ℤ (Fin 𝒢.s)).injective (by rw [← hp, h, map_zero]))
  set n := p.natTrailingDegree
  obtain ⟨q, hq⟩ : Polynomial.X ^ n ∣ p :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hq0Aux : q.coeff 0 = p.coeff n := by
    rw [hq, Polynomial.coeff_X_pow_mul']; simp
  set Q := (optionEquivLeft ℤ (Fin 𝒢.s)).symm q
  have hQ : ∀ {S : Type} [CommRing S] (y : S) (t : Fin 𝒢.s → S),
      aeval (fun o : Option (Fin 𝒢.s) => o.elim y t) Q =
        q.eval₂ (aeval t : MvPolynomial (Fin 𝒢.s) ℤ →ₐ[ℤ] S).toRingHom y := by
    intro S _ y t; rw [aevalEqOptionEquivLeft_8]; simp [Q]
  have hQf : aeval (fun o : Option (Fin 𝒢.s) => o.elim f 𝒢.T) Q = 0 := by
    rw [aevalEqOptionEquivLeft_8] at hPe
    rw [hQ]
    rw [← hp, hq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hPe
    exact (mul_eq_zero.mp hPe).resolve_left (pow_ne_zero _ rEqZero)
  have hmem : ∀ o : Option (Fin 𝒢.s), o.elim f 𝒢.T ∈ 𝒢.z.A := by
    intro o; cases o
    · exact hA
    · exact 𝒢.mem _
  obtain ⟨-, hvalAux⟩ := mvPolyEq_3 𝒢.z _ hmem Q
  have hcomp : (𝒢.z.val ∘ fun o : Option (Fin 𝒢.s) => o.elim f 𝒢.T) =
      fun o => o.elim 0 (𝒢.z.val ∘ 𝒢.T) := by
    funext o; cases o
    · exact hvAux
    · rfl
  rw [hQf, valEqZero2, hcomp, hQ, Polynomial.eval₂_at_zero, hq0Aux] at hvalAux
  refine hH (p.coeff n) ?_ ?_ hvalAux.symm
  · exact mt Polynomial.trailingCoeff_eq_zero.mp hp0
  · simpa using sizeAux_2 (by omega) le_rfl (sizeBound_2 (Nat.le_succ L)) (optionEquivLeftCoeff_3 hPs n)
end Arithmetic.V.SharpForm
end
end

/- P.M58040 -/
section
namespace Arithmetic.V.SharpForm.ErrCond_2
open AbcStatement (tower)
/-- 证明 n ≤ 2 ^ n。 -/ private theorem sLePow (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
/-- 估计 (logA N S : ℕ) 的上界。 -/ private theorem clogLeExp {N : ℕ+} {n S W : ℕ} (hN : (N : ℕ) ≤ 2 ^ n) (hS : S ≤ W) :
    (logA N S : ℕ) ≤ 2 ^ (W * (n + W * 2 ^ W)) := by
  have h1 : (2 ^ S).factorial ≤ 2 ^ (W * 2 ^ W) :=
    calc (2 ^ S).factorial ≤ (2 ^ S) ^ 2 ^ S := Nat.factorial_le_pow _
      _ = 2 ^ (S * 2 ^ S) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul hS (Nat.pow_le_pow_right two_pos hS))
  have h2 : (logA N S : ℕ) = (N * (2 ^ S).factorial) ^ S := by
    rw [logA, PNat.pow_coe, PNat.mul_coe]
    rfl
  rw [h2, mul_comm W, pow_mul, pow_add]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul hN h1) _).trans (Nat.pow_le_pow_right (by positivity) hS)
/-- 证明 Real.log x ≤ n。 -/ private theorem logBd7 {x n : ℕ} (hx : 0 < x) (h : x ≤ 2 ^ n) : Real.log x ≤ n := by
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
  calc Real.log x ≤ Real.log (2 ^ n) := Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)
    _ = n * Real.log 2 := Real.log_pow _ _
    _ ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg _) h2
/-- 以 (2 ^ y : ℕ) 作为左端的上界。 -/ private theorem logLePow_80 {n S S' W y : ℕ} (hn : n ≤ W) (hS : S ≤ W) (hS' : S' ≤ W) (hW : 1 ≤ W) (hy : 4 * W + 4 ≤ y) :
    2 * Real.log ((logA 1 S ^ n * logA (logA 1 S) S' : ℕ+) : ℕ) + (1 + 2 * Real.log (logA (logA 1 S) S : ℕ)) ≤
      (2 ^ y : ℕ) := by
  have h1 := clogLeExp (N := 1) (n := 0) le_rfl hS
  have h2 := clogLeExp h1 hS
  have h3 := clogLeExp h1 hS'
  generalize logA (logA 1 S) S' = N₃ at h3
  generalize logA (logA 1 S) S = N₂ at h2
  generalize logA 1 S = N₁ at h1
  have hvAux := sLePow W
  have hy' : (2 ^ W) ^ 4 * 16 ≤ 2 ^ y := by
    rw [← pow_mul, show 16 = 2 ^ 4 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  generalize 2 ^ W = v at h1 h2 h3 hvAux hy'
  have hv1 : 1 ≤ v := hW.trans hvAux
  have e1 : W * (0 + W * v) ≤ v ^ 3 := by
    calc W * (0 + W * v) ≤ v * (0 + v * v) := by gcongr
      _ = v ^ 3 := by ring
  have e2 : W * (W * (0 + W * v) + W * v) ≤ 2 * v ^ 4 := by
    calc _ ≤ v * (v ^ 3 + v * v) := by gcongr
      _ = v ^ 4 + v ^ 3 := by ring
      _ ≤ _ := by have := Nat.pow_le_pow_right hv1 (show 3 ≤ 4 by norm_num); omega
  have h4 : ((N₁ ^ n * N₃ : ℕ+) : ℕ) ≤ 2 ^ (3 * v ^ 4) := by
    rw [PNat.mul_coe, PNat.pow_coe, show 3 * v ^ 4 = v ^ 3 * v + 2 * v ^ 4 by ring, pow_add, pow_mul]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left (h1.trans (Nat.pow_le_pow_right two_pos e1)) _).trans
      (Nat.pow_le_pow_right (by positivity) (hn.trans hvAux))) (h3.trans (Nat.pow_le_pow_right two_pos e2))
  have l1 := logBd7 (N₁ ^ n * N₃).pos h4
  have l2A := logBd7 N₂.pos (h2.trans (Nat.pow_le_pow_right two_pos e2))
  have expLeNorm : 2 * (3 * v ^ 4) + (1 + 2 * (2 * v ^ 4)) ≤ 2 ^ y := by
    have := Nat.one_le_pow 4 v hv1
    omega
  generalize 3 * v ^ 4 = p at l1 expLeNorm
  generalize 2 * v ^ 4 = p' at l2A expLeNorm
  generalize 2 ^ y = Y at expLeNorm
  have logLeMul : (2 * p + (1 + 2 * p') : ℝ) ≤ Y := by exact_mod_cast expLeNorm
  linarith
/-- 证明 4 * dimA (g + 1) 4 ≤ dimA g 5。 -/ private theorem dimBound_44 (g : ℕ) : 4 * dimA (g + 1) 4 ≤ dimA g 5 := by
  have : dimA (g + 1) 4 ≤ (2 * (1000 * (g + 1))) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  rw [mul_pow] at this
  rw [dimEq_5 g 4, dimA, dimA] at *
  nlinarith [Nat.zero_le ((1000 * (g + 1)) ^ 4 * g)]
/-- 证明 4 * dimA a 5 ≤ 2 ^ dimA g 3。 -/ private theorem facBd2 {g a : ℕ} (ha : a = g + 1 + ((g + 2) ^ (2 * g + 3)) ^ g) : 4 * dimA a 5 ≤ 2 ^ dimA g 3 := by
  have h1 : ((g + 2) ^ (2 * g + 3)) ^ g ≤ 2 ^ ((g + 2) * (2 * g + 3) * g) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (sLePow _) _) _
  have h2 : 1000 * (a + 1) ≤ 2 ^ ((g + 2) * (2 * g + 3) * g + (g + 2) + 11) := by
    have b1A := sLePow (g + 2)
    have b2A : 1 ≤ 2 ^ ((g + 2) * (2 * g + 3) * g) := Nat.one_le_two_pow
    rw [pow_add, pow_add, ha]
    generalize ((g + 2) ^ (2 * g + 3)) ^ g = M at h1
    generalize 2 ^ ((g + 2) * (2 * g + 3) * g) = u at h1 b2A
    generalize 2 ^ (g + 2) = v at b1A
    nlinarith [Nat.mul_le_mul b2A b1A, Nat.mul_le_mul h1 (show 1 ≤ v by omega)]
  have h3 : 2 + ((g + 2) * (2 * g + 3) * g + (g + 2) + 11) * 5 ≤ dimA g 3 := by
    rw [dimA, mul_pow]
    nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos h3)
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 5)
/-- 以 size (c + 2) 作为左端的上界。 -/ private theorem finsuppLeCard {g q s c : ℕ} (h : q + s ≤ g) (hc : (g + 2) * (2 * g + 5) ≤ c) :
    (q + 1) * (s + s + size c * (g + 2) ^ (2 * g + 3)) ≤ size (c + 2) := by
  have h1 : (g + 2) ^ (2 * g + 5) ≤ size c :=
    (Nat.pow_le_pow_left (sLePow _) _).trans ((pow_mul _ _ _).ge.trans
      (Nat.pow_le_pow_right two_pos (hc.trans (sLePow c))))
  have h2 : size (c + 2) = size c ^ 4 := by rw [size, size, ← pow_mul, pow_add, show 2 ^ 2 = 4 by norm_num]
  have h3 : (g + 2) ^ (2 * g + 3) ≤ size c := (Nat.pow_le_pow_right (by omega) (by omega)).trans h1
  have h4 : (g + 2) ^ 2 ≤ size c := (Nat.pow_le_pow_right (by omega) (by omega)).trans h1
  rw [h2]
  generalize (g + 2) ^ (2 * g + 3) = M at h3
  generalize size c = S at h3 h4
  have h5 : 2 * (g + 2) ≤ S := by nlinarith
  calc (q + 1) * (s + s + S * M) ≤ S * (S + S * S) := Nat.mul_le_mul (by omega) (by gcongr; omega)
    _ = S ^ 2 * (1 + S) := by ring
    _ ≤ S ^ 2 * S ^ 2 := Nat.mul_le_mul le_rfl (by nlinarith)
    _ = S ^ 4 := by ring
/-- 选取 a 等，使所列约束同时成立。 -/ theorem existsDimTower {g j x : ℕ} (hx : j + 1 ≤ (g + 1) * 2 ^ x) :
    ∃ a L N, NumHt g j (2 ^ dimA g 5 + x) (tower 3 (dimA g 3)) (tower 4 (dimA g 4)) a L N := by
  obtain ⟨a, ha⟩ : ∃ a, a = g + 1 + ((g + 2) ^ (2 * g + 3)) ^ g := ⟨_, rfl⟩
  have hga : g + 1 ≤ a := ha ▸ Nat.le_add_right _ _
  have hl := facBd2 ha
  have c1 := dimBound_44 g
  have c2 := aLtDim (a := a) (show 0 < 5 by norm_num)
  have c3A : dimA (g + 1) 5 ≤ dimA a 5 := dimBound_10 5 hga
  have ofNatH : dimA (g + 1) 4 ≤ dimA (g + 1) 5 := dimBound_2 _ (by norm_num)
  have ofNat2 : dimA (g + 1) 3 ≤ dimA (g + 1) 4 := dimBound_2 _ (by norm_num)
  have dvdRflAlg : dimA (g + 1) 2 ≤ dimA (g + 1) 3 := dimBound_2 _ (by norm_num)
  have dvdRflMk := aLtDim (a := g + 1) (show 0 < 2 by norm_num)
  have htRkBd : dimA a 3 ≤ dimA a 5 := dimBound_2 _ (by norm_num)
  have mkHu : dimA g 2 ≤ dimA (g + 1) 2 := dimBound_10 2 (Nat.le_succ g)
  have valuePosOneNeZero : 2 * dimA g 3 ≤ dimA g 4 := dimBound_6 g 3
  have arithmeticConstantTuple_3 := aLtDim (a := g) (show 0 < 3 by norm_num)
  have hAddCommEq : (g + 2) * (2 * g + 5) ≤ dimA g 2 := by
    rw [dimA, mul_pow]
    nlinarith [Nat.zero_le (g ^ 2)]
  have t3A : ∀ c, tower 3 c = size (2 ^ c) := fun _ => rfl
  have univPiFinset : ∀ c, tower 4 c = 2 ^ size (2 ^ c) := fun _ => rfl
  have hβ : size (dimA g 5) ≤ 2 ^ (2 ^ dimA g 5 + x) := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  have hsq : ∀ c, size (c + 1) = size c * size c := fun c => by rw [size, size, ← pow_add, pow_succ, mul_two]
  have ltTransPolyEqLt : 2 ^ dimA g 3 + 1 ≤ 2 ^ dimA g 4 := Nat.pow_lt_pow_right one_lt_two (show dimA g 3 < dimA g 4 by omega)
  rw [t3A, univPiFinset]
  generalize 2 ^ dimA g 3 = p at hl ltTransPolyEqLt
  generalize 2 ^ dimA g 4 = p' at ltTransPolyEqLt
  refine ⟨a, _, _, rfl, hga, rfl, sizeBound_2 (by omega), fun q s h => ?_, ?_, fun s n y hs hn hy => ?_, ?_, fun n hn => ?_⟩
  · exact (finsuppLeCard h hAddCommEq).trans ((sizeBound_2 (by omega)).trans hβ)
  · exact (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.le_add_right _ _)
  · have hM : g + 2 ≤ (g + 2) ^ (2 * g + 3) := Nat.le_self_pow (by omega) _
    generalize (g + 2) ^ (2 * g + 3) = M at ha hy hM
    have b1A := (Nat.pow_le_pow_left hy n).trans (Nat.pow_le_pow_right (by omega) hn)
    have b2A := (Nat.pow_le_pow_left (show s ≤ M by omega) n).trans (Nat.pow_le_pow_right (by omega) hn)
    omega
  · have b1A : g + 1 ≤ size (g + 1 + dimA (g + 1) 3) := (Nat.le_add_right _ _).trans (szBd3 _)
    have b2A : size (g + 1 + dimA (g + 1) 3 + 1) ≤ size (dimA g 5) := sizeBound_2 (by omega)
    rw [hsq] at b2A
    rw [pow_add]
    change _ ≤ size (dimA g 5) * 2 ^ x
    generalize size (g + 1 + dimA (g + 1) 3) = S at b1A b2A
    calc (j + 1) * S ≤ S * 2 ^ x * S := Nat.mul_le_mul_right _ (hx.trans (Nat.mul_le_mul_right _ b1A))
      _ = S * S * 2 ^ x := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ b2A
  · have b1A := szBd3 p
    have b2A : size (p + 1) ≤ size p' := sizeBound_2 ltTransPolyEqLt
    rw [hsq] at b2A
    exact logLePow_80 (W := size p) (by omega) (sizeBound_2 (by omega)) (sizeBound_2 (by omega)) (by omega)
      (by nlinarith [show 5 ≤ size p by omega])
end Arithmetic.V.SharpForm.ErrCond_2
end

/- P.M48999 -/
section
namespace Arithmetic.V.SharpForm
open ErrCond_2
/-- 证明条件 ErrCond_2。 -/ theorem errCond_3 : ErrCond_2 := by
  intro hPL hbal injectiveAlgebraMap_25 hLP hstrictImpl hSR hCe independentAux_5 hBC independentAux_4 independentAux_2 err15 e err hDF
  exact addGtErr hPL hbal injectiveAlgebraMap_25 hLP hstrictImpl hSR hCe independentAux_5 hBC independentAux_4 independentAux_2 (err15 e err hDF) dimLog _ _ fun g j =>
    existsDimTower ((Nat.lt_pow_succ_log_self one_lt_two _).le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)))
end Arithmetic.V.SharpForm
end

/- P.M90250 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open NumberField Module Arithmetic.V.EffectiveForm Arithmetic.IsComplete
open AbcStatement (tower)
namespace TowerCondArithCond_2
/-- 证明有界非零多项式关系的存在性。 -/ private theorem exceptionalAux {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩
/-- 证明条件 NumFieldDimCond_4 e' err'。 -/ private theorem errAux_12 {e e' : ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℝ → ℝ} (h : NumFieldDimCond_4 e err)
    (he : ∀ g d, e g d ≤ e' g d) (hErrBd : ∀ g d L, 1 ≤ d → 0 ≤ L → err g d L ≤ err' g d L) :
    NumFieldDimCond_4 e' err' := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  rcases h g k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP with hx | hb
  · exact Or.inl (exceptionalAux (he _ _) hx)
  · refine Or.inr fun c T D hh hc hD =>
      (hb c T D hh hc hD).trans (add_le_add le_rfl (hErrBd _ _ _ ?_ ?_))
    · exact Module.finrank_pos
    · apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
/-- 证明条件 NumFieldDimCond_2 e' err'。 -/ private theorem errAux_6 {e e' : ℕ → ℕ → ℕ → ℕ} {err err' : ℕ → ℕ → ℕ → ℝ → ℝ} (h : NumFieldDimCond_2 e err)
    (he : ∀ g j d, e g j d ≤ e' g j d) (hErrBd : ∀ g j d L, 1 ≤ d → 0 ≤ L → err g j d L ≤ err' g j d L) :
    NumFieldDimCond_2 e' err' := by
  intro g j k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  rcases h g j k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP with hx | hb
  · exact Or.inl (exceptionalAux (he _ _ _) hx)
  · refine Or.inr fun c T D hh hc hD =>
      (hb c T D hh hc hD).trans (add_le_add le_rfl (hErrBd _ _ _ _ ?_ ?_))
    · exact Module.finrank_pos
    · apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
/-- 证明 n ≤ 2 ^ n。 -/ private theorem sLePow (n : ℕ) : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le
/-- 证明 2 ^ x + 2 ^ y ≤ 2 ^ (x + y)。 -/ private theorem powBoundAux_1803 {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    2 ^ x + 2 ^ y ≤ 2 ^ (x + y) := by
  have h1 : 2 ≤ 2 ^ x := by simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hx
  have h2 : 2 ≤ 2 ^ y := by simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hy
  rw [pow_add]
  nlinarith
/-- 估计 x 的上界。 -/ private theorem yLeTower : ∀ (h x : ℕ), x ≤ tower h x
  | 0, _ => le_rfl
  | h + 1, x => (yLeTower h x).trans (sLePow _)
/-- 估计 tower h x 的上界。 -/ private theorem monotoneTower : ∀ (h : ℕ) {x y : ℕ}, x ≤ y → tower h x ≤ tower h y
  | 0, _, _, hxy => hxy
  | h + 1, _, _, hxy => Nat.pow_le_pow_right (by norm_num) (monotoneTower h hxy)
/-- 估计 tower h x + tower h y 的上界。 -/ private theorem towerBoundAux_2 :
    ∀ (h : ℕ) {x y : ℕ}, 1 ≤ x → 1 ≤ y → tower h x + tower h y ≤ tower h (x + y)
  | 0, _, _, _, _ => le_rfl
  | h + 1, x, y, hx, hy =>
    (powBoundAux_1803 (hx.trans (yLeTower h x)) (hy.trans (yLeTower h y))).trans
      (Nat.pow_le_pow_right (by norm_num) (towerBoundAux_2 h hx hy))
/-- 估计 tower (h + 1) x * tower (h + 1) y 的上界。 -/ private theorem towerBoundAux_13 (h : ℕ) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    tower (h + 1) x * tower (h + 1) y ≤ tower (h + 1) (x + y) := by
  change 2 ^ tower h x * 2 ^ tower h y ≤ 2 ^ tower h (x + y)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (towerBoundAux_2 h hx hy)
/-- 归纳得 tower (h + 1) x = tower h (2 ^ x)。 -/ private theorem towerEq_2 (h x : ℕ) : tower (h + 1) x = tower h (2 ^ x) := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg (2 ^ ·) ih
/-- 证明 tower 5 x = tower 4 (2 ^ x)。 -/ private theorem towerEq_5 (x : ℕ) : tower 5 x = tower 4 (2 ^ x) := towerEq_2 4 x
/-- 证明 1 ≤ dimA g k。 -/ private theorem oneLeLog_3 (g k : ℕ) : 1 ≤ dimA g k := by
  have : 0 < dimA g k := by unfold dimA; positivity
  omega
/-- 以 2 * 10 ^ 15 * (b + 1) ^ 5 作为左端的上界。 -/ private theorem unifLeCard {g b : ℕ} (h : g ≤ b) :
    10 ^ 4 * (b + 1) ^ 3 + dimA g 5 + dimA g 4 + 2 * b + 160 ≤ 2 * 10 ^ 15 * (b + 1) ^ 5 := by
  unfold dimA
  have hq : 1000 * (g + 1) ≤ 1000 * (b + 1) := by omega
  have hb : b ≤ b + 1 := by omega
  have hp : 1 ≤ b + 1 := by omega
  generalize b + 1 = p at hq hb hp ⊢
  have h5 : (1000 * (g + 1)) ^ 5 ≤ 1000 ^ 5 * p ^ 5 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hq 5
  have h4 : (1000 * (g + 1)) ^ 4 ≤ 1000 ^ 4 * p ^ 4 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hq 4
  have hPowEqPowLePowRight_2 : p ^ 4 ≤ p ^ 5 := Nat.pow_le_pow_right hp (by norm_num)
  have dualCond_5 : p ^ 3 ≤ p ^ 5 := Nat.pow_le_pow_right hp (by norm_num)
  have dep131 : p ≤ p ^ 5 := by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 5 by norm_num)
  nlinarith
/-- 估计 tower 4 z + tower 4 z' 的上界。 -/ private theorem towerBoundAux_30 {z z' x y j n : ℕ} (hz : 1 ≤ z) (hz' : 1 ≤ z') (he : z + z' = Nat.log 2 (j + 1) * x + y)
    (h : x + y ≤ n) : tower 4 z + tower 4 z' ≤ tower 3 ((j + 2) ^ n) := by
  have hl : 2 ^ Nat.log 2 (j + 1) ≤ j + 2 := (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
  refine (towerBoundAux_2 4 hz hz').trans ?_
  rw [he, towerEq_2 3]
  refine monotoneTower 3 (le_trans ?_ (Nat.pow_le_pow_right (by omega) h))
  rw [pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hl _) (Nat.pow_le_pow_left (by omega) _)
/-- 以 tower 3 ((j + 2) ^ 2 ^ y) 作为左端的上界。 -/ private theorem towerBoundAux_25 {u c e y j : ℕ} (he : 1 ≤ e) (h : u + (c + 2) + e ≤ y) :
    tower 4 (2 ^ u * (2 ^ c + (Nat.log 2 (j + 1) + 1) + 1)) + tower 4 e ≤ tower 3 ((j + 2) ^ 2 ^ y) := by
  refine towerBoundAux_30 (x := 2 ^ u) (y := 2 ^ u * (2 ^ c + 2) + e) (Nat.one_le_iff_ne_zero.mpr (by positivity)) he
    (by ring) ?_
  have h1 : 2 ^ u + 2 ^ u * (2 ^ c + 2) ≤ 2 ^ (u + (c + 2)) := by
    have : 0 < 2 ^ c := by positivity
    rw [pow_add, pow_add]
    nlinarith [Nat.zero_le (2 ^ u), Nat.mul_le_mul_left (2 ^ u) this]
  calc _ ≤ 2 ^ (u + (c + 2)) + 2 ^ e := by
        have := sLePow e
        omega
    _ ≤ 2 ^ (u + (c + 2) + e) := powBoundAux_1803 (by omega) he
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h
/-- 以 threeFold (g + d) j 作为左端的上界。 -/ private theorem towerLeAdd (g j d : ℕ) :
    towerAux (g + d) (dimLog g j) + (d + 1) * tower 4 (dimA g 4) ≤ threeFold (g + d) j := by
  have h4 := oneLeLog_3 g 4
  have hm : (d + 1) * tower 4 (dimA g 4) ≤ tower 4 (d + 1 + dimA g 4) :=
    (Nat.mul_le_mul_right _ (yLeTower 4 (d + 1))).trans (towerBoundAux_13 3 (by omega) h4)
  have hs := unifLeCard (show g ≤ g + d by omega)
  rw [towerAux, dimLog, threeFold]
  generalize 10 ^ 4 * (g + d + 1) ^ 3 = u at hs ⊢
  generalize 2 * 10 ^ 15 * (g + d + 1) ^ 5 = y at hs ⊢
  generalize dimA g 5 = c at hs ⊢
  generalize dimA g 4 = e at hs h4 hm ⊢
  exact (Nat.add_le_add_left hm _).trans (towerBoundAux_25 (by omega) (by omega))
/-- 证明 threeFold b j ≤ fiveExponentials b。 -/ private theorem leSelfPowLe {b j : ℕ} (h : j ≤ b) : threeFold b j ≤ fiveExponentials b := by
  have hs : j + 2 + 2 * 10 ^ 15 * (b + 1) ^ 5 ≤ 10 ^ 16 * (b + 1) ^ 5 := by
    have : b + 1 ≤ (b + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
    generalize (b + 1) ^ 5 = q at this ⊢
    omega
  rw [threeFold, fiveExponentials]
  generalize 2 * 10 ^ 15 * (b + 1) ^ 5 = y at hs ⊢
  generalize 10 ^ 16 * (b + 1) ^ 5 = z at hs ⊢
  rw [towerEq_5, towerEq_2 3]
  refine monotoneTower 3 ((Nat.pow_le_pow_left (sLePow _) _).trans ?_)
  rw [← pow_mul]
  refine Nat.pow_le_pow_right (by norm_num) ((Nat.mul_le_mul_right _ (sLePow _)).trans ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) hs
/-- 证明 tower 3 (dimA g 3) ≤ tower 4 (dimA g 4)。 -/ private theorem towerBoundAux_40 (g : ℕ) : tower 3 (dimA g 3) ≤ tower 4 (dimA g 4) := by
  have h : dimA g 3 ≤ dimA g 4 := by
    unfold dimA
    exact Nat.pow_le_pow_right (by positivity) (by norm_num)
  exact (monotoneTower 3 h).trans (sLePow _)
/-- 证明 A + B ≤ E 等条件。 -/ private theorem addBound_736 {A B C E d : ℕ} (hB : B ≤ C) (h : A + (d + 1) * C ≤ E) :
    A + B ≤ E ∧ ∀ L : ℝ, L + A + ((d * C : ℕ) : ℝ) ≤ L + E := by
  rw [add_mul, one_mul] at h
  refine ⟨by omega, fun L => ?_⟩
  have h' : ((A + d * C : ℕ) : ℝ) ≤ (E : ℝ) := Nat.cast_le.2 (by omega)
  rw [Nat.cast_add] at h'
  linarith
end TowerCondArithCond_2
open TowerCondArithCond_2 in
/-- 证明条件 TowerCondArithCond_2。 -/ theorem hbalancedTower : TowerCondArithCond_2 := by
  intro hAD hbalanced hBC
  have h : ArithCond_32 :=
    errAux_6 (hAD (fun n β d => towerAux (n + d) β) (fun n β d L => L + towerAux (n + d) β) hbalanced)
      (fun g j d => (addBound_736 (towerBoundAux_40 g) (towerLeAdd g j d)).1)
      fun g j d L _ _ => (addBound_736 (towerBoundAux_40 g) (towerLeAdd g j d)).2 L
  refine ⟨h, errAux_12 h.errGt (fun g d => ?_) fun g d _ _ _ =>
    (add_le_add) le_rfl (Nat.cast_le.2 (leSelfPowLe (Nat.le_add_right g d))), hBC⟩
  rw [atSum]
  exact leSelfPowLe (Nat.le_add_right g d)
end Arithmetic.V.SharpForm
end
end

/- P.M56595 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Arithmetic.V.EffectiveForm
variable {K : Type} [Field K] {n : ℕ}
/-- 取值为 {H | H ≠ 0 ∧ BddDegA g H}。 -/ private def evalEqZero_4 (n g : ℕ) : Set (MvPolynomial (Option (Fin n)) ℤ) :=
  {H | H ≠ 0 ∧ BddDegA g H}
/-- 用系数定义 mvPolyAux_247。 -/ private def mvPolyAux_247 (g : ℕ) (H : MvPolynomial (Option (Fin n)) ℤ) :
    (Option (Fin n) → Fin (g + 1)) → ℤ :=
  fun m => H.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
/-- 分类得 (H.coeff d).natAbs ≤ 2 ^ g。 -/ private theorem coeffLeSupport {g : ℕ} {H : MvPolynomial (Option (Fin n)) ℤ} (hH : BddDegA g H)
    (d : Option (Fin n) →₀ ℕ) : (H.coeff d).natAbs ≤ 2 ^ g := by
  by_cases hd : d ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      hd).trans hH.2
  · rw [MvPolynomial.notMem_support_iff.mp hd]
    simp
/-- 证明 H.coeff d = 0。 -/ private theorem mvPolyEqZero_12 {g : ℕ} {H : MvPolynomial (Option (Fin n)) ℤ}
    (hH : BddDegA g H) {d : Option (Fin n) →₀ ℕ} {i : Option (Fin n)} (hi : g < d i) :
    H.coeff d = 0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr (by omega)
  have := Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) hmem
  exact lt_of_le_of_lt hH.1 (lt_of_lt_of_le hi this)
/-- 证明条件 InjOn。 -/ private theorem injOnMvPoly (g : ℕ) : Set.InjOn (mvPolyAux_247 (n := n) g) (evalEqZero_4 n g) := by
  intro H hH H' hHAux h
  ext d
  by_cases hd : ∀ i, d i ≤ g
  · have hd' : d = Finsupp.equivFunOnFinite.symm fun i =>
        ((⟨d i, Nat.lt_succ_of_le (hd i)⟩ : Fin (g + 1)) : ℕ) := by
      ext i
      simp
    rw [hd']
    exact congrFun h fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩
  · push Not at hd
    obtain ⟨i, hi⟩ := hd
    rw [mvPolyEqZero_12 hH.2 hi, mvPolyEqZero_12 hHAux.2 hi]
/-- 证明所列各项基数条件。 -/ private theorem ncardLeCard_3 (g : ℕ) : (evalEqZero_4 n g).Finite ∧
    (evalEqZero_4 n g).ncard ≤ (2 ^ (g + 1) + 1) ^ ((g + 1) ^ (n + 1)) := by
  classical
  set box : Finset ((Option (Fin n) → Fin (g + 1)) → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-(2 ^ g : ℤ)) (2 ^ g) with prodMulDistribHprod
  have hmaps : Set.MapsTo (mvPolyAux_247 g) (evalEqZero_4 n g) (box : Set _) := by
    intro H hH
    rw [Finset.mem_coe, prodMulDistribHprod, Fintype.mem_piFinset]
    intro m
    have hc := coeffLeSupport hH.2 (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
    have hc' : ((mvPolyAux_247 g H m).natAbs : ℤ) ≤ 2 ^ g := by exact_mod_cast hc
    rw [Finset.mem_Icc]
    rw [← Int.abs_eq_natAbs] at hc'
    exact abs_le.mp hc'
  have hinj := injOnMvPoly (n := n) g
  have hcard : box.card = (2 ^ (g + 1) + 1) ^ ((g + 1) ^ (n + 1)) := by
    rw [prodMulDistribHprod, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_option, Fintype.card_fin, Fintype.card_fin, Int.card_Icc]
    congr 1
    have : (2 ^ g + 1 - -(2 ^ g : ℤ)) = ((2 ^ (g + 1) + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [this, Int.toNat_natCast]
  refine ⟨Set.Finite.of_finite_image ((box.finite_toSet).subset hmaps.image_subset) hinj, ?_⟩
  rw [← hcard, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard_of_injOn _ hmaps hinj (box.finite_toSet)
/-- 用多项式取值定义 polynomialAux_25。 -/ private def polynomialAux_25 (T : Fin n → K) (H : MvPolynomial (Option (Fin n)) ℤ) : Polynomial K :=
  Polynomial.map (aeval T : MvPolynomial (Fin n) ℤ →ₐ[ℤ] K).toRingHom
    (optionEquivLeft ℤ (Fin n) H)
/-- 化简左端为 (polynomialAux_25 T H).eval f。 -/ private theorem aevalEqRange_3 (T : Fin n → K) (f : K) (H : MvPolynomial (Option (Fin n)) ℤ) :
    aeval (fun o : Option (Fin n) => o.elim f T) H = (polynomialAux_25 T H).eval f := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [polynomialAux_25]
  | add p q hp hq =>
    simp only [map_add, polynomialAux_25, Polynomial.map_add, Polynomial.eval_add] at *
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, polynomialAux_25, Polynomial.map_mul, Polynomial.eval_mul] at *
    rw [hp]
    cases i with
    | none => simp [optionEquivLeft_X_none]
    | some i => simp [optionEquivLeft_X_some]
/-- 证明 polynomialAux_25 T H 非零。 -/ private theorem polynomialNeZero_12 [CharZero K] {T : Fin n → K} (hT : AlgebraicIndependent ℚ T)
    {H : MvPolynomial (Option (Fin n)) ℤ} (hH : H ≠ 0) : polynomialAux_25 T H ≠ 0 := by
  have hinj : Function.Injective (aeval T : MvPolynomial (Fin n) ℤ →ₐ[ℤ] K) := by
    intro p q hpq
    have hp : aeval T (MvPolynomial.map (algebraMap ℤ ℚ) p) =
        aeval T (MvPolynomial.map (algebraMap ℤ ℚ) q) := by
      rw [aeval_map_algebraMap, aeval_map_algebraMap]
      exact hpq
    exact map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (hT hp)
  have hNeA : optionEquivLeft ℤ (Fin n) H ≠ 0 := by
    rwa [ne_eq, EmbeddingLike.map_eq_zero_iff]
  obtain ⟨k, hk⟩ := Polynomial.ext_iff.not.mp hNeA |> not_forall.mp
  intro h0
  apply hk
  have h1 := congrArg (fun p : Polynomial K => p.coeff k) h0
  simp only [polynomialAux_25, Polynomial.coeff_map, Polynomial.coeff_zero] at h1
  rw [Polynomial.coeff_zero]
  exact hinj (by simpa using h1)
/-- 证明 (polynomialAux_25 T H).natDegree ≤ g。 -/ private theorem polynomialLeG (T : Fin n → K) {g : ℕ}
    {H : MvPolynomial (Option (Fin n)) ℤ} (hH : BddDegA g H) : (polynomialAux_25 T H).natDegree ≤ g :=
  (Polynomial.natDegree_map_le).trans <| by
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans hH.1
/-- 以 size (dimA g 2) 作为左端的上界。 -/ private theorem finsuppLeCard (g n : ℕ) (hn : n ≤ g) :
    (2 ^ (g + 1) + 1) ^ ((g + 1) ^ (n + 1)) * g ≤ size (dimA g 2) := by
  unfold size dimA
  obtain ⟨A, hA⟩ : ∃ A, A = g + 1 := ⟨_, rfl⟩
  rw [← hA]
  have hA1 : 1 ≤ A := by omega
  have h1 : 2 ^ A + 1 ≤ 2 ^ (A + 1) := by
    have := Nat.one_le_two_pow (n := A)
    rw [pow_succ]
    omega
  have h2 : A ^ (n + 1) ≤ A ^ A := Nat.pow_le_pow_right hA1 (by omega)
  have h3 : A ^ A ≤ 2 ^ (A * A) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le A
  have hAle : A + 1 ≤ 2 ^ A := Nat.lt_two_pow_self
  have hg : g ≤ 2 ^ A := by have := (Nat.lt_two_pow_self (n := A)).le; omega
  have step1A : (2 ^ A + 1) ^ (A ^ (n + 1)) * g ≤ 2 ^ ((A + 1) * 2 ^ (A * A)) * 2 ^ A := by
    apply Nat.mul_le_mul _ hg
    calc (2 ^ A + 1) ^ (A ^ (n + 1)) ≤ (2 ^ (A + 1)) ^ (A ^ (n + 1)) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ ((A + 1) * A ^ (n + 1)) := by rw [← pow_mul]
      _ ≤ 2 ^ ((A + 1) * 2 ^ (A * A)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (h2.trans h3))
  have step2Impl : (A + 1) * 2 ^ (A * A) + A ≤ 2 ^ (A * A + A + 1) := by
    have e1 : (A + 1) * 2 ^ (A * A) ≤ 2 ^ (A * A + A) := by
      rw [pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ hAle
    have e2 : A ≤ 2 ^ (A * A + A) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [pow_succ]
    omega
  have step3 : A * A + A + 1 ≤ (1000 * A) ^ 2 := by nlinarith
  calc (2 ^ A + 1) ^ (A ^ (n + 1)) * g ≤ 2 ^ ((A + 1) * 2 ^ (A * A)) * 2 ^ A := step1A
    _ = 2 ^ ((A + 1) * 2 ^ (A * A) + A) := by rw [pow_add]
    _ ≤ 2 ^ 2 ^ (A * A + A + 1) := Nat.pow_le_pow_right (by norm_num) step2Impl
    _ ≤ 2 ^ 2 ^ (1000 * A) ^ 2 :=
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) step3)
/-- 证明条件 CharZeroAlgIndependent。 -/ theorem hcardToFinset : CharZeroAlgIndependent := by
  intro K _ _ n g T hn hT
  classical
  obtain ⟨hfin, hcard⟩ := ncardLeCard_3 (n := n) g
  set S : Finset K := hfin.toFinset.biUnion fun H => (polynomialAux_25 T H).roots.toFinset with hS
  have hsub : {f | AlgOfSize g T f} ⊆ (S : Set K) := by
    rintro f ⟨H, hH0, boundedDegree_138, hRankLtAleph0IffEq⟩
    rw [Finset.mem_coe, hS, Finset.mem_biUnion]
    refine ⟨H, hfin.mem_toFinset.mpr ⟨hH0, boundedDegree_138⟩, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (polynomialNeZero_12 hT hH0), Polynomial.IsRoot,
      ← aevalEqRange_3]
    exact hRankLtAleph0IffEq
  refine ⟨S.finite_toSet.subset hsub, (Set.ncard_le_ncard hsub S.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  calc S.card ≤ ∑ H ∈ hfin.toFinset, (polynomialAux_25 T H).roots.toFinset.card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _H ∈ hfin.toFinset, g := by
      apply Finset.sum_le_sum
      intro H hH
      have hHAux := hfin.mem_toFinset.mp hH
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
        (polynomialLeG T hHAux.2))
    _ = hfin.toFinset.card * g := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 ^ (g + 1) + 1) ^ ((g + 1) ^ (n + 1)) * g := by
      apply Nat.mul_le_mul_right
      rw [← Set.ncard_eq_toFinset_card _ hfin]
      exact hcard
    _ ≤ size (dimA g 2) := finsuppLeCard g n hn
end Arithmetic.V.SharpForm
end
end

/- P.M53447 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open NumberField Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.IsComplete Variety
open AbcStatement (tower)
namespace TowerCondArithCond
/-- 证明有界非零多项式关系的存在性。 -/ theorem exceptionalAux {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩
/-- 证明 size L ≤ size L'。 -/ theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
/-- 证明 L ≤ size L。 -/ theorem szBd3 (L : ℕ) : L ≤ size L :=
  (Nat.lt_two_pow_self (n := L)).le.trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self (n := L)).le)
/-- 证明条件 IsTranscendenceBasis ℚ τ。 -/ theorem isTranscendenceBasisAux_2 {K ι : Type} [Field K] [CharZero K] {τ : ι → K}
    (hτ : AlgebraicIndependent ℚ τ) (h : ∀ f, ∃ g, AlgOfSize g τ f) :
    IsTranscendenceBasis ℚ τ := by
  refine hτ.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun f => ?_⟩
  obtain ⟨g, H, hH, -, hz⟩ := h f
  by_contra hf
  have hi := (hτ.option_iff_transcendental f).2 hf
  have h0 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hi (by rw [MvPolynomial.aeval_map_algebraMap, hz, map_zero])
  exact hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
    (by rw [h0, map_zero]))
/-- 证明 V.dim ≤ s。 -/ theorem dimBound {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ}
    (𝒜 : V.Atlas q s) : V.dim ≤ s := by
  simpa using Fintype.card_le_of_injective 𝒜.base (𝒜.independent.injective.of_comp)
/-- 证明函数在给定点的正则性。 -/ theorem regAt_4 {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ}
    (𝒜 : V.Atlas q s) {x : V.X} {i : Fin (q + 1)} (hx : x ∈ (𝒜.U i).1) (j : Fin s) :
    RegAt x (𝒜.t i j) :=
  (𝒜.coordinates i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hx
/-- 证明 m.factorial ^ k 整除右端。 -/ theorem factorialDivisibility_4 (m : ℕ) : ∀ k : ℕ, m.factorial ^ k ∣ (k * m).factorial
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (Nat.mul_dvd_mul_right (factorialDivisibility_4 m k) _).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
/-- 证明左端整除 ((factorial M : ℕ+) : ℕ)。 -/ theorem logDivisibility {S M : ℕ} (h : S * 2 ^ S ≤ M) :
    ((logA 1 S : ℕ+) : ℕ) ∣ ((factorial M : ℕ+) : ℕ) := by
  rw [logA, PNat.pow_coe, PNat.mul_coe, PNat.one_coe, one_mul]
  exact (factorialDivisibility_4 _ S).trans (Nat.factorial_dvd_factorial h)
/-- 证明 w.bound N ≤ w.bound N'。 -/ theorem boundBound (hL : NumFieldPlaceCond) {F : Type} [Field F] [NumberField F] (w : PlaceA F)
    {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨c, hc⟩ := h
  have hc₀ : 0 < c := Nat.pos_of_ne_zero fun h₀ => N'.ne_zero (by rw [hc, h₀, mul_zero])
  have hN : N' = N * ⟨c, hc₀⟩ := PNat.eq hc
  obtain ⟨h₁, h₂, -⟩ := (hL F).2.1 w N ⟨c, hc₀⟩
  obtain ⟨h₃, -⟩ := (hL F).2.1 w ⟨c, hc₀⟩ 1
  rw [hN, h₂]
  exact le_mul_of_one_le_right (zero_le_one.trans h₁) h₃
/-- 归纳得 y + 2 ≤ 2 ^ y。 -/ theorem addLePow_57 {y : ℕ} (hy : 2 ≤ y) : y + 2 ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ]; omega
/-- 估计 g + 1 + dimA (g + 1) 5 + 1 的上界。 -/ theorem dimLePow_4 (g : ℕ) :
    g + 1 + dimA (g + 1) 5 + 1 ≤ 2 ^ 2 ^ (10 ^ 16 * (g + 1) ^ 5) := by
  have hc : dimA (g + 1) 5 = 10 ^ 15 * (g + 2) ^ 5 := by simp only [dimA]; ring
  have h₁ : (g + 2) ^ 5 ≤ 32 * (g + 1) ^ 5 :=
    calc (g + 2) ^ 5 ≤ (2 * (g + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      _ = 32 * (g + 1) ^ 5 := by ring
  have h₂ : g + 1 ≤ (g + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  set y := 10 ^ 16 * (g + 1) ^ 5 with hy
  have h₃ : g + 1 + dimA (g + 1) 5 + 1 ≤ 4 * y := by
    rw [hc, hy]; nlinarith
  have h₄ : 2 ≤ y := by
    rw [hy]; nlinarith
  have h₅ : 4 * y < 2 ^ (y + 2) :=
    calc 4 * y < 4 * 2 ^ y := by have := Nat.lt_two_pow_self (n := y); omega
      _ = 2 ^ (y + 2) := by rw [pow_add]; norm_num [mul_comm]
  exact h₃.trans (h₅.le.trans (Nat.pow_le_pow_right (by norm_num) (addLePow_57 h₄)))
/-- 以 fiveExponentials g 作为左端的上界。 -/ theorem sizeBound_16 (g : ℕ) :
    size (g + 1 + dimA (g + 1) 5) * 2 ^ size (g + 1 + dimA (g + 1) 5) ≤ fiveExponentials g := by
  set m := g + 1 + dimA (g + 1) 5
  have hm := dimLePow_4 g
  have h₁ : size m * 2 ^ size m ≤ 2 ^ (2 * size m) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := size m)).le
  have h₂ : 2 * size m ≤ 2 ^ 2 ^ (m + 1) := by
    have h := Nat.one_le_two_pow (n := m)
    calc 2 * size m = 2 ^ (2 ^ m + 1) := by rw [size, pow_succ']
      _ ≤ 2 ^ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by rw [pow_succ]; omega)
  have h₃ : size m * 2 ^ size m ≤ 2 ^ 2 ^ 2 ^ (m + 1) :=
    h₁.trans (Nat.pow_le_pow_right (by norm_num) h₂)
  refine h₃.trans ?_
  change _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ 2 ^ (10 ^ 16 * (g + 1) ^ 5)
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num)
    (Nat.pow_le_pow_right (by norm_num) hm))
end TowerCondArithCond
open TowerCondArithCond in
/-- 证明条件 TowerCondArithCond。 -/ theorem hsizeIndependent : TowerCondArithCond := by
  intro hL hD hP hA hB g k _ _ V q s 𝒜 hsize F _ _ _ P hPU
  obtain ⟨z, hzPAux, hzAImpl, hloc, hValEq⟩ := hP k V F P
  obtain ⟨hτ, evalEqPoly, hderAux⟩ := hD k V 𝒜.τ 𝒜.independent
  have hreg : ∀ i j, 𝒜.t i j ∈ z.A := fun i j => (hzAImpl _).2 (regAt_4 𝒜 (hPU i) j)
  let 𝒢 : Germ F :=
    { K := V.K
      s := V.dim
      T := 𝒜.τ
      basis := isTranscendenceBasisAux_2 𝒜.independent hτ
      D := fun i => evalEqPoly i
      dual := fun i j => by
        rw [hderAux]
        rcases eq_or_ne i j with rfl | h
        · simp
        · simp [h, h.symm]
      z := z
      isLocal := hloc
      mvPolyEqEval := hValEq
      mem := fun i => hreg 0 (𝒜.base i) }
  have hdim : V.dim ≤ s := dimBound 𝒜
  have hqs : q + s ≤ g := hsize.1
  have hS := sizeBound_16 g
  have htLeRk : size (g + 1 + dimA (g + 1) 5) ≤ fiveExponentials g :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans hS
  by_cases hR : 𝒢.MidMask (g + 1) 2 (g + 1) 1
  · right
    intro w i hbest j
    have hAevalEq_14 : ∀ i j, 𝒢.CoeffEvalH 2 (g + 1) (𝒜.t i j) := fun i j => by
      obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hsize.2 i j
      have hg : g ≤ size (g + 1) := (Nat.le_succ g).trans (szBd3 _)
      exact ⟨hreg i j, H, hH,
        ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩
    obtain ⟨i₀, hi₀⟩ := hB F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t hR (by omega)
      (fun i j => ⟨𝒜.ne_zero i j, hAevalEq_14 i j⟩) (hA k V q s 𝒜 evalEqPoly hderAux).1 w
    have hB₁ : 1 ≤ w.bound (logA 1 (size (g + 1 + dimA (g + 1) 5))) := ((hL F).2.1 w _ 1).1
    refine (hbest.2 i₀ (hPU i₀) _ hB₁ (fun j => ?_) j).trans
      (boundBound hL w (logDivisibility hS))
    rw [← hzPAux]
    exact hi₀ j
  · left
    have hex : ∃ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 ∧
        submoduleMatrix.NumberFieldSide.MatDer 2 (size (g + 1 + dimA (g + 1) 1)) H ∧
          MvPolynomial.aeval (z.val ∘ 𝒜.τ) H = 0 := by
      by_contra hNeA
      push Not at hNeA
      exact hR ⟨show V.dim ≤ g + 1 by omega, le_rfl, le_rfl, fun H h₀ hs => hNeA H h₀ hs⟩
    obtain ⟨H, h₀, ⟨hd, hc⟩, hz⟩ := hex
    have hle : size (g + 1 + dimA (g + 1) 1) ≤ fiveExponentials g :=
      (sizeBound_2 (by
        have : dimA (g + 1) 1 ≤ dimA (g + 1) 5 := by
          unfold dimA; exact Nat.pow_le_pow_right (by omega) (by norm_num)
        omega)).trans htLeRk
    refine exceptionalAux hle ⟨H, h₀, ⟨hd, hc⟩, ?_⟩
    rw [← hzPAux]
    exact hz
end Arithmetic.V.SharpForm
end
end

/- P.M48732 -/
section
namespace Arithmetic.One
open Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm
/-- 逐项验证 MatrixSectionsModelGateData 所需的条件。 -/ theorem modelAux_12 (model : ArithRelativeFormCond) : MatrixSectionsModelGateData :=
  ⟨aEqEmpty, sumEqEvalEq, valuationEqArch, cardCardSum, model, bGtHc⟩
open Arithmetic.submoduleMatrix.NumberFieldSide in
/-- 证明条件 ArithSubmodMatrixCond_2。 -/ theorem aevalDerivationLeRfl : ArithSubmodMatrixCond_2 PrimeCharPCond.arithmeticSubmodMatrix_3 := fun _ _ _ _ _ _ S hd hX hdb hrel =>
  PrimeCharPCond.leAddLeftLeAddRight powLePowRightTotalDegreeNeg finrankBoundFinrankNonneg arithmeticSubmodMatrix_10 hcoefOneLePow natDegreeAux
    (arithmeticSubmodMatrix_28 finrankBoundFinrankNonneg (aevalDerivation arithmeticSubmodMatrix_10)) (fun _ => le_rfl) S hd hX hdb hrel
/-- 证明条件 AbcStatement.SharpInequalityAllDegrees。 -/ theorem abcStatementSharpInequalityAll_3 (step : MatIsSymmCases) : AbcStatement.SharpInequalityAllDegrees := fun d n F _ _ hF x h0 h1 =>
  (dualContractionCoordinateCompare aevalDerivationLeRfl submoduleMatrix.NumberFieldSide.abcStatementLtLog submoduleMatrix.NumberFieldSide.monoAux_8
    step d n F hF x h0 h1).trans (add_le_add le_rfl (Nat.cast_le.2 (finrankBoundPowLePowRight d n)))
/-- 给出 AbcStatement.SharpInequalityAllDegrees 的充要条件。 -/ theorem abcStatementIff_2 : AbcStatement.SharpInequalityAllDegrees ↔ AbcStatement.SharpInequalityAtTowerCond := Iff.rfl
end Arithmetic.One
end

/- P.M71101 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Arithmetic.IsComplete Arithmetic.IsComplete.LiftCond_21 Arithmetic.V.SchemeSetting Variety
namespace ErrCond_5
/-- 证明 1 ≤ O.valuation c⁻¹。 -/ private theorem oneLeVal_4 {K : Type} [Field K] (O : ValuationSubring K) {c : K}
    (hc : c ∈ O) (hc0 : c ≠ 0) : 1 ≤ O.valuation c⁻¹ := by
  have h1 : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 hc
  calc (1 : _) = O.valuation c⁻¹ * O.valuation c := by
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
    _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_right' h1
/-- 证明 c ≠ 0 ∧ κ / φ * J = c⁻¹。 -/ private theorem cNeMul_4 {K : Type} [Field K] {κ φ c J : K} (hκ : κ ≠ 0) (hφ : φ ≠ 0)
    (h : κ⁻¹ * φ = c * J) : c ≠ 0 ∧ κ / φ * J = c⁻¹ := by
  have hcJ : c * J ≠ 0 := h ▸ mul_ne_zero (inv_ne_zero hκ) hφ
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hcJ
  refine ⟨hc0, ?_⟩
  have hφ' : φ = κ * (c * J) := by rw [← h, ← mul_assoc, mul_inv_cancel₀ hκ, one_mul]
  rw [hφ']
  field_simp [right_ne_zero_of_mul hcJ]
/-- 证明 f 非零。 -/ private theorem fNeZero {k : Type} [Field k] {V : Variety k} {D : V.Divisor}
    {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1) (hf : D.EqnCond_3 U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)
/-- 证明 (∑ j, c j • e j) x = ∑ j, c j * e j x。 -/ private theorem sumEq_9 {K : Type} [Field K] [CharZero K] {n : ℕ} (c : Fin n → K)
    (e : Fin n → Derivation ℚ K K) (x : K) : (∑ j, c j • e j) x = ∑ j, c j * e j x := by
  change ((∑ j, c j • e j : Derivation ℚ K K) : K →ₗ[ℚ] K) x = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl
/-- 化简左端为 d l。 -/ private theorem derivationEq_105 {K : Type} [Field K] [CharZero K] {n : ℕ}
    (evalEqPoly : Module.Basis (Fin n) K (Derivation ℚ K K)) (d : Fin n → Derivation ℚ K K)
    {y : Fin n → K} (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (l : Fin n) :
    derivationAux_14 (fun j => evalEqPoly j) y l = d l := by
  let C : Matrix (Fin n) (Fin n) K := Matrix.of fun l j => evalEqPoly.repr (d l) j
  have hsum : ∀ l, d l = ∑ j, C l j • evalEqPoly j := fun l => (evalEqPoly.sum_repr (d l)).symm
  have hValueNonneg_31 : C * Matrix.of (fun a i => evalEqPoly a (y i)) = 1 := by
    ext l i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := hd i l
    rw [hsum l, sumEq_9] at h
    simp only [Matrix.of_apply]
    rw [h]
    by_cases hilAux : i = l
    · subst hilAux; simp
    · simp [hilAux, Ne.symm hilAux]
  have hinv : (Matrix.of fun a i => evalEqPoly a (y i))⁻¹ = C := Matrix.inv_eq_left_inv hValueNonneg_31
  unfold derivationAux_14
  rw [hinv, hsum l]
/-- 归纳得 foldrAux_2 δ L x = foldrAux_2 δ' L x。 -/ private theorem foldrEq_33 {S S' K : Type} [CommRing S] [CommRing S'] [Field K] [Algebra S K]
    [Algebra S' K] {n : ℕ} {δ : Fin n → Derivation S K K} {δ' : Fin n → Derivation S' K K}
    (h : ∀ l x, δ l x = δ' l x) (L : List (Fin n)) (x : K) :
    foldrAux_2 δ L x = foldrAux_2 δ' L x := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change δ a (foldrAux_2 δ L x) = δ' a (foldrAux_2 δ' L x)
    rw [ih, h]
/-- 给出 matrixDet_2 δ u 的等价表达式。 -/ private theorem matrixEq_251 {K : Type} [Field K] [CharZero K] {n : ℕ} (δ : Fin n → Derivation ℚ K K)
    (u : Fin n → K) : matrixDet_2 δ u = arithmeticEqMvPoly δ u / ∏ i, u i := by
  rw [← matrixEqProd, ← Matrix.det_transpose]
  rfl
/-- 选取 i 使 ArithCond_2 O (𝒜.t i)。 -/ private theorem exetaleChart (hC : ValSubringAlgebraMapCond_7) {k : Type} [Field k] [NumberField k]
    {V : Variety k} {q s : ℕ} (𝒜 : V.Atlas q s) (O : ValuationSubring V.K)
    (hO : ∀ c : ℚ, (c : V.K) ∈ O) : ∃ i, ArithCond_2 O (𝒜.t i) := by
  have hk : ∀ c : k, algebraMap k V.K c ∈ O := fun c =>
    ArithCond_2.fMemO_2 (t := (Empty.elim : Empty → V.K)) ⟨hO, fun j => j.elim⟩
      (Subalgebra.algebraMap_mem _ c)
  obtain ⟨x, hx⟩ := hC k V O hk
  obtain ⟨i, hi⟩ := 𝒜.covers x
  exact ⟨i, hO, fun j => hx _ ((𝒜.coordinates i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hi)⟩
/-- 证明 σ * f ^ m ∈ O。 -/ private theorem powMemO_2 {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ}
    (𝒜 : V.Atlas q s) {i : Fin (q + 1)} {A : V.Divisor} {m : ℕ} {f σ : V.K}
    (hf : A.EqnCond_3 (𝒜.U i) f) (hσ : A.WittVectorMvPolyCond m σ) (O : ValuationSubring V.K)
    (hO : ArithCond_2 O (𝒜.t i)) : σ * f ^ m ∈ O := by
  refine hO.fMemO_2 (((𝒜.coordinates i) _).1 fun x hx => ?_)
  have hx0 : A.eqn x ≠ 0 := A.eqnNeZero x
  have hsplit : σ * f ^ m = σ * A.eqn x ^ m * (f / A.eqn x) ^ m := by
    rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m hx0)]
  rw [hsplit]
  exact (localRing x).mul_mem (hσ x) ((localRing x).pow_mem (hf x hx).2.1 m)
end ErrCond_5
open ErrCond_5 in
/-- 证明条件 ErrCond_5。 -/ theorem errCond_2 : ErrCond_5 := by
  intro hC hMulDistinct_2 hFE hCF hDF k _ _ V q s 𝒜 evalEqPoly hderAux
  refine ⟨exetaleChart hC 𝒜, fun i hU => ⟨fun K φ κ hK hκ => ?_,
    fun A m f σ hf hσ O hO => powMemO_2 𝒜 hf hσ O hO⟩⟩
  have hValueNonneg_22 : κ ≠ 0 := fNeZero hU hκ
  have hConstEqZero : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  refine ⟨fun O hO => ?_, fun D h hD hh => ?_⟩
  · obtain ⟨I, c, hOneBound_27, hc⟩ := hCF k V (𝒜.U i) s (𝒜.t i) K (φ • dim4 𝒜.τ) κ O hU
      (𝒜.coordinates i) hK hκ hO
    have hform : κ⁻¹ * φ = c * arithmeticEqMvPoly (fun j => evalEqPoly j) (𝒜.t i ∘ I) :=
      mulEq_316 hFE (hMulDistinct_2 k V) evalEqPoly hderAux hc
    obtain ⟨hc0, heq⟩ := cNeMul_4 hValueNonneg_22 hConstEqZero hform
    refine ⟨I, ?_⟩
    rw [show arithmeticEqMvPoly evalEqPoly (𝒜.t i ∘ I) = arithmeticEqMvPoly (fun j => evalEqPoly j) (𝒜.t i ∘ I) from rfl, heq]
    exact oneLeVal_4 O hOneBound_27 hc0
  · intro O hO
    obtain ⟨I, d, u, hd, ⟨c, hOneBound_27, hc⟩, hu, hvAux⟩ :=
      hDF k V (𝒜.U i) s (𝒜.t i) K D (φ • dim4 𝒜.τ) κ h O hU (𝒜.coordinates i) hK hκ hD hh hO
    let y : Fin V.dim → V.K := 𝒜.t i ∘ I
    let d' : Fin V.dim → Derivation ℚ V.K V.K := fun l => (d l).restrictScalars ℚ
    have hd' : ∀ a l, d' l (y a) = if a = l then 1 else 0 := hd
    have hform : κ⁻¹ * φ = c * arithmeticEqMvPoly (fun j => evalEqPoly j) y :=
      mulEq_316 hFE (hMulDistinct_2 k V) evalEqPoly hderAux hc
    obtain ⟨hc0, hAlgebraMapEqSub⟩ := cNeMul_4 hValueNonneg_22 hConstEqZero hform
    have hjd : arithmeticEqMvPoly d' u = arithmeticEqMvPoly (fun j => evalEqPoly j) u * (Matrix.of fun j l => d' l (𝒜.τ j)).det :=
      matrixEq_494 hderAux d' u
    have hjm : arithmeticEqMvPoly (fun j => evalEqPoly j) y * (Matrix.of fun j l => d' l (𝒜.τ j)).det = 1 :=
      matrixEqOne_49 hderAux d' hd'
    have hjacImpl : arithmeticEqMvPoly d' u = arithmeticEqMvPoly d u := rfl
    rw [hjacImpl] at hjd
    have key : κ / φ * h * matrixDet_2 (fun j => evalEqPoly j) u = (h * arithmeticEqMvPoly d u / ∏ a, u a) * c⁻¹ := by
      rw [matrixEq_251, ← hAlgebraMapEqSub]
      linear_combination (-(κ / φ * h * arithmeticEqMvPoly (fun j => evalEqPoly j) u / ∏ a, u a)) * hjm +
        (-(h / (∏ a, u a) * (κ / φ * arithmeticEqMvPoly (fun j => evalEqPoly j) y))) * hjd
    refine ⟨u, fun a => ?_, ?_⟩
    · rcases hu a with ⟨l, hl⟩ | ⟨L, hlen, hl⟩
      · exact Or.inl ⟨l, hl.symm⟩
      · refine Or.inr ⟨I, L, hlen, ?_⟩
        rw [hl]
        exact foldrEq_33 (fun l x => by rw [derivationEq_105 evalEqPoly d' hd' l]; rfl) L h
    · rw [show matrixDet_2 evalEqPoly u = matrixDet_2 (fun j => evalEqPoly j) u from rfl, key, map_mul]
      exact one_le_mul hvAux (oneLeVal_4 O hOneBound_27 hc0)
end Arithmetic.V.SharpForm
end
end

/- P.M04144 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
open MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)
/-- 证明条件 Arithmetic.CharZeroH k Q J (rename e H)。 -/ private theorem arithmeticRename {ι κ : Type} (e : ι ≃ κ) {k Q : ℕ} {J : ℝ} {H : MvPolynomial ι ℤ}
    (h : Arithmetic.CharZeroH k Q J H) : Arithmetic.CharZeroH k Q J (rename e H) := by
  refine ⟨(totalDegree_rename_le _ _).trans h.1, fun d => ?_⟩
  have hd : d = Finsupp.mapDomain e (Finsupp.mapDomain e.symm d) := by
    rw [← Finsupp.mapDomain_comp, e.self_comp_symm, Finsupp.mapDomain_id]
  rw [hd, coeff_rename_mapDomain _ e.injective]
  exact h.2 _
/-- 证明条件 ArithCond_6。 -/ theorem valDual : ArithCond_6 := by
  classical
  intro updateAux_19 hRootHzero_2 hcardAux_6 𝒢 a X L A J τ _ ω hcard hA algebraMapAux_156
  obtain ⟨hsa, hALeL, hL, hX, m, hm, hrel⟩ := algebraMapAux_156
  obtain ⟨U, X', L', m', hMulEqBy_13, hCardinalEq_2, hHm, ⟨ρ, hρ, het⟩, hm', transcendentalAlgebraMap_9⟩ :=
    hcardAux_6 𝒢.s τ a X L A m J (𝒢.z.val ∘ 𝒢.T) ω hcard hA hALeL hL hX hm hrel
  have hX' : 2 ≤ X' := hX.trans hMulEqBy_13
  have hcard2 : card (Fin 𝒢.s) + card τ ≤ 2 ^ a := by
    rw [Fintype.card_fin]; exact hcard.trans (Nat.lt_two_pow_self).le
  obtain ⟨𝒢', ε, c, e, hc, he, hT, -⟩ :=
    hRootHzero_2 ℚ ℚ 𝒢 a X' L' (Fin 𝒢.s) τ 𝒢.T U ρ ω hsa (hALeL.trans hCardinalEq_2) hX' hcard2
      (fun k => ((updateAux_19 ℚ 𝒢 a X' L').2.1 hX').2 k) hρ het
  have hs' : 𝒢'.s ≤ 𝒢.s + card τ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at h
    rw [← h]
    exact Nat.add_le_add_left (Finset.card_le_univ U) _
  have hvalAux : 𝒢'.z.val ∘ 𝒢'.T = Sum.elim (𝒢.z.val ∘ 𝒢.T) (ω ∘ Subtype.val) ∘ e.symm := by
    funext k
    obtain ⟨j, rfl⟩ := e.surjective k
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rcases j with i | u
    · rw [he, ε.coord, (ε.val _ (𝒢.mem i)).2]
      rfl
    · rw [hT]
      exact (hc u).2
  refine ⟨𝒢', ε, c, X', L' + dimA a 1, hMulEqBy_13, hCardinalEq_2.trans (Nat.le_add_right _ _), hHm, hs',
    fun i => (hc i), fun k hk => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := e.surjective k
    rcases j with i | u
    · exact absurd ⟨i, (he i).symm⟩ hk
    · exact ⟨u, (hT u).symm⟩
  · refine ⟨hs'.trans hcard, (hALeL.trans hCardinalEq_2).trans (Nat.le_add_right _ _), by omega, hX', m', hm',
      fun H hH toNatAux_17 => ?_⟩
    rw [hvalAux, ← aeval_rename]
    exact transcendentalAlgebraMap_9 _ ((rename_injective _ e.symm.injective).ne_iff.2 (by simpa using hH)) (arithmeticRename e.symm toNatAux_17)
end Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
end
end

/- P.M13160 -/
section
namespace Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
namespace DimCond_4
/-- 证明 dimA a 1 + 3 ≤ A。 -/ theorem dimLeA_2 {a A : ℕ} (hA : dimA a 3 ≤ A) : dimA a 1 + 3 ≤ A := by
  have hc : 1000 ≤ dimA a 1 := by
    unfold dimA
    simp only [pow_one]
    omega
  have h3 : dimA a 3 = dimA a 1 ^ 3 := by
    unfold dimA
    rw [pow_one]
  have toIntegerAux : dimA a 1 + 3 ≤ dimA a 1 ^ 3 := by
    rw [show dimA a 1 ^ 3 = dimA a 1 * dimA a 1 * dimA a 1 by ring]
    nlinarith [Nat.mul_le_mul hc hc]
  omega
/-- 证明 L ≤ exLogCard a A L i 等条件。 -/ theorem lLeAdd_2 {a A L : ℕ} (hA : 1 ≤ A) :
    ∀ i, L ≤ exLogCard a A L i ∧ exLogCard a A L i ≤ exLogCard a A L (i + 1) := by
  intro i
  have step : ∀ j, exLogCard a A L j ≤ exLogCard a A L (j + 1) := by
    intro j
    show exLogCard a A L j ≤ A * (exLogCard a A L j + dimA a 1) + 2
    nlinarith
  refine ⟨?_, step i⟩
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (step i)
/-- 估计 exLogCard a A L i + dimA a 1 的上界。 -/ theorem dimLePow_3 {a A L : ℕ} (hA : dimA a 3 ≤ A) (hL : 0 < L) :
    ∀ i, exLogCard a A L i + dimA a 1 ≤ A ^ (2 * i + 1) * L := by
  have h3 := dimLeA_2 hA
  intro i
  induction i with
  | zero =>
    show L + dimA a 1 ≤ A ^ (2 * 0 + 1) * L
    rw [show 2 * 0 + 1 = 1 from rfl, pow_one]
    nlinarith
  | succ i ih =>
    show A * (exLogCard a A L i + dimA a 1) + 2 + dimA a 1 ≤ A ^ (2 * (i + 1) + 1) * L
    have hB : 1 ≤ A ^ (2 * i + 2) * L :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
    have e1 : A * (A ^ (2 * i + 1) * L) = A ^ (2 * i + 2) * L := by ring
    have e2 : A ^ (2 * (i + 1) + 1) * L = A * (A ^ (2 * i + 2) * L) := by ring
    have hmul : A * (exLogCard a A L i + dimA a 1) ≤ A * (A ^ (2 * i + 1) * L) :=
      Nat.mul_le_mul_left A ih
    rw [e2]
    rw [e1] at hmul
    nlinarith
end DimCond_4
/-- 证明条件 DimCond_4。 -/ theorem dimCond : DimCond_4 := by
  intro a A L i hA hL
  have h1 : 1 ≤ A := by have := DimCond_4.dimLeA_2 hA; omega
  exact ⟨(DimCond_4.lLeAdd_2 h1 i).1, (DimCond_4.lLeAdd_2 h1 i).2, DimCond_4.dimLePow_3 hA hL i⟩
end Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
end

/- P.M96266 -/
section
namespace Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
namespace DimCond_7
/-- 证明 2 * dimA a 1 + 3 ≤ A。 -/ private theorem dimLeA {a A : ℕ} (hA : dimA a 3 ≤ A) : 2 * dimA a 1 + 3 ≤ A := by
  have hc : 1000 ≤ dimA a 1 := by simp only [dimA, pow_one]; omega
  have h3 : dimA a 3 = dimA a 1 * dimA a 1 * dimA a 1 := by simp only [dimA]; ring
  rw [h3] at hA
  have h4 : 3 * dimA a 1 ≤ dimA a 1 * dimA a 1 := Nat.mul_le_mul_right _ (by omega)
  have h5 : dimA a 1 * dimA a 1 ≤ dimA a 1 * dimA a 1 * dimA a 1 := Nat.le_mul_of_pos_right _ (by omega)
  omega
/-- 证明两侧 A 的值相同。 -/ private theorem dimEq_29 (a A L i : ℕ) :
    A * (exLogCard a A L (i + 1) + dimA a 1) = A * (A * (exLogCard a A L i + dimA a 1)) + A * (dimA a 1 + 2) := by
  simp only [exLogCard]
  ring
/-- 以 A ^ (2 * i + 2) * L 作为左端的上界。 -/ private theorem bound {a A L : ℕ} (hA : 2 * dimA a 1 + 3 ≤ A) (hL : 0 < L) (i : ℕ) :
    A * (exLogCard a A L i + dimA a 1) + A * (dimA a 1 + 2) ≤ A ^ (2 * i + 2) * L := by
  induction i with
  | zero =>
    simp only [exLogCard, Nat.mul_zero, Nat.zero_add, pow_two]
    rw [← Nat.mul_add, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have : (2 * dimA a 1 + 3) * L ≤ A * L := Nat.mul_le_mul_right L hA
    nlinarith
  | succ i ih =>
    rw [dimEq_29]
    have hA2 : 2 ≤ A := by omega
    set z := A * (exLogCard a A L i + dimA a 1)
    set B := A * (dimA a 1 + 2)
    have h1 : A * z + B + B ≤ A * (z + B) := by nlinarith
    have h2 : A * (z + B) ≤ A * (A ^ (2 * i + 2) * L) := Nat.mul_le_mul_left A ih
    have h3 : A * (A ^ (2 * i + 2) * L) ≤ A ^ (2 * (i + 1) + 2) * L := by
      have e : A ^ (2 * (i + 1) + 2) * L = A * A * (A ^ (2 * i + 2) * L) := by ring
      rw [e, Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega
end DimCond_7
/-- 证明条件 DimCond_7。 -/ theorem dimCond_4 : DimCond_7 := by
  intro a A L n hA hL hn
  have hA' := DimCond_7.dimLeA hA
  have hb := DimCond_7.bound hA' hL n
  have hc : n + 1 ≤ dimA a 1 := by
    simp only [dimA, pow_one]
    omega
  have : dimA a 1 + 2 ≤ A * (dimA a 1 + 2) := Nat.le_mul_of_pos_left _ (by omega)
  omega
end Arithmetic.V.SharpForm.TopologicalSpaceENNRealCond
end

/- P.M13443 -/
section
namespace Arithmetic.V.SharpForm
open TopologicalSpaceENNRealCond
/-- 由 liftCond_169 推出 LiftCond_9。 -/ theorem valDual_2 : LiftCond_9 :=
  liftCond_169 mvPolyNeZeroIff hzeroHx sizeBoundSize subAux_40 dimCond dimCond_4 hsizeSize keyCard valDual
end Arithmetic.V.SharpForm
end

/- P.M99960 -/
section
namespace Arithmetic.V.SharpForm
/-- 证明条件 DualCondCond_6。 -/ theorem basisMemSized : DualCondCond_6 := by
  intro sumElimAux_5 hSized F _ _ 𝒢 a X L
  have hexpAux := isTranscendenceBasisIntermediate_5 sumElimAux_5
  have aevalEqEvalEval := basisAux_3 hSized
  refine ⟨fun X' L' f h₁ h₂ h₃ hf ↦ germCond_2 F 𝒢 X L X' L' f h₁ h₂ h₃ hf,
    fun hX ↦ memSized F 𝒢 X L hX, hexpAux F 𝒢,
    fun ι _ y P h₁ h₂ h₃ h₄ h₅ h₆ ↦ aevalEqEvalEval F 𝒢 a X L ι y P h₁ h₂ h₃ h₄ h₅ h₆, ?_,
    fun f v h₁ h₂ h₃ ↦ ltTwoPowSelfBasis germCond_2 memSized hexpAux aevalEqEvalEval optionEquivLeftInjective
      germCond_4 sizeOneLeTwoPow elimMapZero F 𝒢 a X L f v h₁ h₂ h₃, ?_⟩
  · intro f hR hf
    have hX : 1 ≤ X := le_trans (by norm_num) hR.2.2.1
    have hNeA := optionEquivLeftInjective F 𝒢 a X L f hR hf
    exact ⟨hNeA, germCond_4 F 𝒢 X L f hX hf hNeA⟩
  · intro L' J hD
    refine ⟨(logNonnegHL F 𝒢 a X L L' J hD).1, fun a₁ L₁ L₁' h₁ h₂ h₃ ↦
      ⟨fun h₄ ↦ (logNonnegHL F 𝒢 a X L L' J hD).2 a₁ L₁ L₁' h₁ h₂ h₃ h₄,
        fun k hk ↦ (sizeBoundArith F 𝒢 a X L L' J hD a₁ L₁ k h₁ h₂).1 hk,
        fun k hk ↦ (sizeBoundArith F 𝒢 a X L L' J hD a₁ L₁ k h₁ h₂).2 hk⟩⟩
end Arithmetic.V.SharpForm
end

/- P.M08268 -/
section
noncomputable section
namespace Arithmetic.V.SharpForm
open Polynomial Arithmetic.V.EffectiveForm
/-- 汇集 size、size_zero 等数据。 -/ private structure SizeSizeZeroSizeOneSizeZeroData (R : Type) [CommRing R] where
  size : R → ℕ
  size_zero : size 0 = 0
  sizeEq_2 : ∀ a, size (-a) = size a
  sizeLeMax : ∀ a b, size (a + b) ≤ size a + size b
  sizeEq : ∀ a b, size (a * b) ≤ size a * size b
  size_one : size 1 ≤ 1
variable {R : Type} [CommRing R]
/-- 证明 N.size (a - b) ≤ N.size a + N.size b。 -/ private lemma SizeSizeZeroSizeOneSizeZeroData.sizeEq_3 (N : SizeSizeZeroSizeOneSizeZeroData R) (a b : R) : N.size (a - b) ≤ N.size a + N.size b
    := by
  rw [sub_eq_add_neg, ← N.sizeEq_2 b]; exact N.sizeLeMax _ _
/-- 估计 N.size (∑ i ∈ s, f i) 的上界。 -/ private lemma SizeSizeZeroSizeOneSizeZeroData.sizeBound_5 (N : SizeSizeZeroSizeOneSizeZeroData R) {ι : Type} (s : Finset ι) (f : ι → R) :
    N.size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N.size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [N.size_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (N.sizeLeMax _ _).trans (Nat.add_le_add_left ih _)
/-- 估计 N.size (∏ i ∈ s, f i) 的上界。 -/ private lemma SizeSizeZeroSizeOneSizeZeroData.sizeBound_9 (N : SizeSizeZeroSizeOneSizeZeroData R) {ι : Type} (s : Finset ι) (f : ι → R) :
    N.size (∏ i ∈ s, f i) ≤ ∏ i ∈ s, N.size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using N.size_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (N.sizeEq _ _).trans (Nat.mul_le_mul_left _ ih)
/-- 证明 N.size (u • x) = N.size x。 -/ private lemma SizeSizeZeroSizeOneSizeZeroData.sizeEq_22 (N : SizeSizeZeroSizeOneSizeZeroData R) (u : ℤˣ) (x : R) : N.size (u • x) =
    N.size x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, N.sizeEq_2]
/-- 由 size 构造 sizeNatAbs。 -/ private def sizeNatAbs : SizeSizeZeroSizeOneSizeZeroData ℤ where
  size := Int.natAbs
  size_zero := rfl
  sizeEq_2 := Int.natAbs_neg
  sizeLeMax := Int.natAbs_add_le
  sizeEq a b := (Int.natAbs_mul a b).le
  size_one := le_rfl
/-- 取值为 ∑ a ∈ P.support, N (P.coeff a) * w a。 -/ private def supportCoeff_34 {σ : Type} (N : R → ℕ) (w : (σ →₀ ℕ) → ℕ) (P : MvPolynomial σ R) : ℕ :=
  ∑ a ∈ P.support, N (P.coeff a) * w a
variable {σ : Type}
/-- 给出 supportCoeff_34 N.size w P 的等价表达式。 -/ private lemma supportCoeffEqSize_2 (N : SizeSizeZeroSizeOneSizeZeroData R) (w : (σ →₀ ℕ) → ℕ) {P : MvPolynomial σ
    R} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : supportCoeff_34 N.size w P = ∑ a ∈ s, N.size (P.coeff a) * w a := by
  refine Finset.sum_subset h fun a _ ha => ?_
  rw [show P.coeff a = 0 by simpa using ha, N.size_zero, zero_mul]
/-- 估计 N.size (P.coeff a) * w a 的上界。 -/ private lemma sizeLeSupportCoeff (N : SizeSizeZeroSizeOneSizeZeroData R) (w : (σ →₀ ℕ) → ℕ) (P : MvPolynomial σ R) (a
    : σ →₀ ℕ) :
    N.size (P.coeff a) * w a ≤ supportCoeff_34 N.size w P := by
  by_cases ha : a ∈ P.support
  · exact Finset.single_le_sum (f := fun a => N.size (P.coeff a) * w a)
      (fun _ _ => Nat.zero_le _) ha
  · rw [show P.coeff a = 0 by simpa using ha, N.size_zero, zero_mul]; exact Nat.zero_le _
/-- 证明 w a ≤ supportCoeff_34 N.size w P。 -/ private lemma supportCoeffBound_61 (N : SizeSizeZeroSizeOneSizeZeroData R) (w : (σ →₀ ℕ) → ℕ) (hN : ∀ r : R, r ≠ 0 → 1
    ≤ N.size r) {P : MvPolynomial σ R}
    {a : σ →₀ ℕ} (ha : a ∈ P.support) : w a ≤ supportCoeff_34 N.size w P :=
  calc w a ≤ N.size (P.coeff a) * w a := Nat.le_mul_of_pos_left _ (hN _ (by simpa using ha))
    _ ≤ _ := sizeLeSupportCoeff N w P a
/-- 估计 supportCoeff_34 N.size w (P + Q) 的上界。 -/ private lemma supportCoeffBound_50 (N : SizeSizeZeroSizeOneSizeZeroData R) (w : (σ →₀ ℕ) → ℕ) (P Q : MvPolynomial σ R) :
    supportCoeff_34 N.size w (P + Q) ≤ supportCoeff_34 N.size w P + supportCoeff_34 N.size w Q := by
  classical
  rw [supportCoeffEqSize_2 N w (MvPolynomial.support_add (p := P) (q := Q)),
    supportCoeffEqSize_2 N w (Finset.subset_union_left : P.support ⊆ P.support ∪ Q.support),
    supportCoeffEqSize_2 N w (Finset.subset_union_right : Q.support ⊆ P.support ∪ Q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by simpa using N.sizeLeMax (P.coeff a) (Q.coeff a))
/-- 给出 supportCoeff_34 N.size w (-P) 的等价表达式。 -/ private lemma supportCoeffEq_21 (N : SizeSizeZeroSizeOneSizeZeroData R) (w : (σ →₀ ℕ) → ℕ) (P : MvPolynomial σ R) :
    supportCoeff_34 N.size w (-P) = supportCoeff_34 N.size w P := by
  simp [supportCoeff_34, N.sizeEq_2]
/-- 以 N.size r * w a 作为系数大小的上界。 -/ private lemma supportCoeffLeSize_2 (N : SizeSizeZeroSizeOneSizeZeroData R) (w : (σ →₀ ℕ) → ℕ) (a : σ →₀ ℕ) (r : R) :
    supportCoeff_34 N.size w (MvPolynomial.monomial a r) ≤ N.size r * w a := by
  classical
  rw [supportCoeffEqSize_2 N w MvPolynomial.support_monomial_subset]
  simp
/-- 比较系数大小与有限和。 -/ private lemma supportCoeffBound_69 (N : SizeSizeZeroSizeOneSizeZeroData R) (w : (σ →₀ ℕ) → ℕ) {ι : Type} (s : Finset ι) (f :
    ι → MvPolynomial σ R) :
    supportCoeff_34 N.size w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_34 N.size w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff_34]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_50 N w _ _).trans (Nat.add_le_add_left ih _)
/-- 估计 supportCoeff_34 N.size w (P * Q) 的上界。 -/ private lemma supportCoeffBound_55 (N : SizeSizeZeroSizeOneSizeZeroData R) (w : (σ →₀ ℕ) → ℕ) (hw : ∀ a b, w (a + b) ≤ w a *
    w b) (P Q : MvPolynomial σ R) :
    supportCoeff_34 N.size w (P * Q) ≤ supportCoeff_34 N.size w P * supportCoeff_34 N.size w Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  have e : supportCoeff_34 N.size w P * supportCoeff_34 N.size w Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      (N.size (P.coeff a) * w a) * (N.size (Q.coeff b) * w b) := by
    rw [supportCoeff_34, supportCoeff_34, Finset.sum_mul_sum]
  rw [h, e]
  refine (supportCoeffBound_69 N w _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (supportCoeffBound_69 N w _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (supportCoeffLeSize_2 N w _ _).trans ?_
  calc N.size (P.coeff a * Q.coeff b) * w (a + b)
      ≤ (N.size (P.coeff a) * N.size (Q.coeff b)) * (w a * w b) :=
        Nat.mul_le_mul (N.sizeEq _ _) (hw _ _)
    _ = _ := by ring
/-- 以 N.size r * w 0 作为系数大小的上界。 -/ private lemma supportCoeffLeSize_3 (N : SizeSizeZeroSizeOneSizeZeroData R) (w : (σ →₀ ℕ) → ℕ) (r : R) : supportCoeff_34 N.size w
    (MvPolynomial.C r) ≤ N.size r * w 0 := by
  rw [MvPolynomial.C_apply]; exact supportCoeffLeSize_2 N w 0 r
/-- 用系数定义 lift。 -/ private def SizeSizeZeroSizeOneSizeZeroData.lift (N : SizeSizeZeroSizeOneSizeZeroData R) (w : (σ →₀ ℕ) → ℕ) (finsuppStrictBd : w 0 ≤ 1) (hw : ∀ a b, w (a +
    b) ≤ w a * w b) :
    SizeSizeZeroSizeOneSizeZeroData (MvPolynomial σ R) where
  size := supportCoeff_34 N.size w
  size_zero := by simp [supportCoeff_34]
  sizeEq_2 := supportCoeffEq_21 N w
  sizeLeMax := supportCoeffBound_50 N w
  sizeEq := supportCoeffBound_55 N w hw
  size_one := by
    rw [← MvPolynomial.C_1]
    exact (supportCoeffLeSize_3 N w 1).trans (by simpa using Nat.mul_le_mul N.size_one finsuppStrictBd)
/-- 用幂定义 sumAux_16。 -/ private def sumAux_16 (t : ℕ) (a : σ →₀ ℕ) : ℕ := t ^ (a.sum fun _ e => e)
/-- 以 1 作为左端的上界。 -/ private lemma sumLeOne_19 (t : ℕ) : sumAux_16 t (0 : σ →₀ ℕ) ≤ 1 := by simp [sumAux_16]
/-- 估计 sumAux_16 t (a + b) 的上界。 -/ private lemma sumBound_192 (t : ℕ) (a b : σ →₀ ℕ) :
    sumAux_16 t (a + b) ≤ sumAux_16 t a * sumAux_16 t b := by
  rw [sumAux_16, sumAux_16, sumAux_16,
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), pow_add]
/-- 用多元多项式定义 mvPolyAux_105。 -/ private def mvPolyAux_105 {γ : Type} (t : ℕ) : SizeSizeZeroSizeOneSizeZeroData (MvPolynomial γ ℤ) :=
  sizeNatAbs.lift (sumAux_16 t) (sumLeOne_19 t) (sumBound_192 t)
/-- 证明 1 ≤ sizeNatAbs.size r。 -/ private lemma oneLeSize_3 (r : ℤ) (hr : r ≠ 0) : 1 ≤ sizeNatAbs.size r := Int.natAbs_pos.mpr hr
/-- 证明 1 ≤ (mvPolyAux_105 t).size r。 -/ private lemma oneLeMvPoly_2 {γ : Type} (t : ℕ) (ht : 1 ≤ t) (r : MvPolynomial γ ℤ) (hr : r ≠ 0) :
    1 ≤ (mvPolyAux_105 t).size r := by
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp hr
  have h1 : 1 ≤ sumAux_16 t a := Nat.one_le_pow _ _ ht
  exact (supportCoeffBound_61 sizeNatAbs (sumAux_16 t) oneLeSize_3
    (by simpa using ha : a ∈ r.support)).trans' h1
/-- 证明 (mvPolyAux_105 t).size r ≤ 2 ^ b * t ^ b。 -/ private lemma mvPolyLePow_21 {γ : Type} (t b : ℕ) (ht : 1 ≤ t) (r : MvPolynomial γ ℤ) (hr : BddDegA b
    r) :
    (mvPolyAux_105 t).size r ≤ 2 ^ b * t ^ b := by
  change ∑ a ∈ r.support, (r.coeff a).natAbs * t ^ (a.sum fun _ e => e) ≤ _
  calc _ ≤ ∑ a ∈ r.support, (r.coeff a).natAbs * t ^ b := Finset.sum_le_sum fun a ha =>
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht ((MvPolynomial.le_totalDegree ha).trans
            hr.1))
    _ = (∑ a ∈ r.support, (r.coeff a).natAbs) * t ^ b := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hr.2
/-- 以 m 作为左端的上界。 -/ private lemma mvPolyLeM {γ : Type} (t m : ℕ) : (mvPolyAux_105 t).size (m : MvPolynomial γ ℤ) ≤ m := by
  have e : (m : MvPolynomial γ ℤ) = MvPolynomial.C (m : ℤ) := (map_natCast _ m).symm
  rw [e]
  exact (supportCoeffLeSize_3 sizeNatAbs (sumAux_16 t) _).trans (by simp [sizeNatAbs, sumAux_16])
/-- 以 4 ^ b * t ^ b 作为系数的上界。 -/ private lemma mvPolyLePow_20 {γ : Type} (t b : ℕ) (ht : 1 ≤ t) (g : Polynomial (MvPolynomial γ ℤ))
    (hg : NatDegreeBddDegreeCond b g) (m k : ℕ) : (mvPolyAux_105 t).size ((hasseDeriv m g).coeff k) ≤ 4 ^ b * t ^ b
        := by
  rw [hasseDeriv_coeff]
  by_cases hk : k + m ≤ b
  · refine ((mvPolyAux_105 t).sizeEq _ _).trans ?_
    have h1 : (mvPolyAux_105 t).size (((k + m).choose m : ℕ) : MvPolynomial γ ℤ) ≤ 2 ^ b :=
      (mvPolyLeM t _).trans ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by
          norm_num) hk))
    calc _ ≤ 2 ^ b * (2 ^ b * t ^ b) := Nat.mul_le_mul h1 (mvPolyLePow_21 t b ht _ (hg.2 _))
      _ = 4 ^ b * t ^ b := by rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow]; ring
  · rw [coeff_eq_zero_of_natDegree_lt (by have := hg.1; omega), mul_zero, (mvPolyAux_105 t).size_zero]
    exact Nat.zero_le _
/-- 归纳得 N.size (a ^ k) ≤ N.size a ^ k。 -/ private lemma SizeSizeZeroSizeOneSizeZeroData.sizeBound_7 (N : SizeSizeZeroSizeOneSizeZeroData R) (a : R) (k : ℕ) :
    N.size (a ^ k) ≤ N.size a ^ k := by
  induction k with
  | zero => simpa using N.size_one
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (N.sizeEq _ _).trans (Nat.mul_le_mul_right _ ih)
/-- 取值为 ∑ k ∈ p.support, N (p.coeff k) * s ^ k。 -/ private def supportCoeff_21 (N : R → ℕ) (s : ℕ) (p : R[X]) : ℕ := ∑ k ∈ p.support, N (p.coeff k) * s ^ k
/-- 给出 supportCoeff_21 N.size s p 的等价表达式。 -/ private lemma supportCoeffEqSize (N : SizeSizeZeroSizeOneSizeZeroData R) (s : ℕ) {p : R[X]} {t : Finset ℕ}
    (h : p.support ⊆ t) : supportCoeff_21 N.size s p = ∑ k ∈ t, N.size (p.coeff k) * s ^ k := by
  refine Finset.sum_subset h fun k _ hk => ?_
  rw [show p.coeff k = 0 by simpa using hk, N.size_zero, zero_mul]
/-- 估计 N.size (p.coeff k) * s ^ k 的上界。 -/ private lemma sizeLeSupportCoeff_2 (N : SizeSizeZeroSizeOneSizeZeroData R) (s : ℕ) (p : R[X]) (k : ℕ) :
    N.size (p.coeff k) * s ^ k ≤ supportCoeff_21 N.size s p := by
  by_cases hk : k ∈ p.support
  · exact Finset.single_le_sum (f := fun k => N.size (p.coeff k) * s ^ k)
      (fun _ _ => Nat.zero_le _) hk
  · rw [show p.coeff k = 0 by simpa using hk, N.size_zero, zero_mul]; exact Nat.zero_le _
/-- 估计 supportCoeff_21 N.size s (p + q) 的上界。 -/ private lemma supportCoeffBound_39 (N : SizeSizeZeroSizeOneSizeZeroData R) (s : ℕ) (p q : R[X]) :
    supportCoeff_21 N.size s (p + q) ≤ supportCoeff_21 N.size s p + supportCoeff_21 N.size s q := by
  classical
  rw [supportCoeffEqSize N s (Polynomial.support_add (p := p) (q := q)),
    supportCoeffEqSize N s (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    supportCoeffEqSize N s (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by simpa using N.sizeLeMax (p.coeff k) (q.coeff k))
/-- 给出 supportCoeff_21 N.size s (-p) 的等价表达式。 -/ private lemma supportCoeffEq_8 (N : SizeSizeZeroSizeOneSizeZeroData R) (s : ℕ) (p : R[X]) :
    supportCoeff_21 N.size s (-p) = supportCoeff_21 N.size s p := by
  simp [supportCoeff_21, N.sizeEq_2]
/-- 以 N.size r * s ^ k 作为系数大小的上界。 -/ private lemma supportCoeffLeSize (N : SizeSizeZeroSizeOneSizeZeroData R) (s k : ℕ) (r : R) :
    supportCoeff_21 N.size s (monomial k r) ≤ N.size r * s ^ k := by
  classical
  rw [supportCoeffEqSize N s (Polynomial.support_monomial_subset k r)]
  simp
/-- 比较系数大小与有限和。 -/ private lemma supportCoeffBound_60 (N : SizeSizeZeroSizeOneSizeZeroData R) (s : ℕ) {ι : Type} (u : Finset ι) (f : ι → R[X]) :
    supportCoeff_21 N.size s (∑ i ∈ u, f i) ≤ ∑ i ∈ u, supportCoeff_21 N.size s (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [supportCoeff_21]
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_39 N s _ _).trans (Nat.add_le_add_left ih _)
/-- 估计 supportCoeff_21 N.size s (p * q) 的上界。 -/ private lemma supportCoeffBound_31 (N : SizeSizeZeroSizeOneSizeZeroData R) (s : ℕ) (p q : R[X]) :
    supportCoeff_21 N.size s (p * q) ≤ supportCoeff_21 N.size s p * supportCoeff_21 N.size s q := by
  have h : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j) := by
    conv_lhs => rw [p.as_sum_support, q.as_sum_support]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have e : supportCoeff_21 N.size s p * supportCoeff_21 N.size s q = ∑ i ∈ p.support, ∑ j ∈ q.support,
      (N.size (p.coeff i) * s ^ i) * (N.size (q.coeff j) * s ^ j) := by
    rw [supportCoeff_21, supportCoeff_21, Finset.sum_mul_sum]
  rw [h, e]
  refine (supportCoeffBound_60 N s _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (supportCoeffBound_60 N s _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (supportCoeffLeSize N s _ _).trans ?_
  calc N.size (p.coeff i * q.coeff j) * s ^ (i + j)
      ≤ (N.size (p.coeff i) * N.size (q.coeff j)) * (s ^ i * s ^ j) :=
        Nat.mul_le_mul (N.sizeEq _ _) (pow_add s i j).le
    _ = _ := by ring
/-- 用系数定义 mvPolyTrivSqZeroExt。 -/ private def SizeSizeZeroSizeOneSizeZeroData.mvPolyTrivSqZeroExt (N : SizeSizeZeroSizeOneSizeZeroData R) (s : ℕ) : SizeSizeZeroSizeOneSizeZeroData R[X] where
  size := supportCoeff_21 N.size s
  size_zero := by simp [supportCoeff_21]
  sizeEq_2 := supportCoeffEq_8 N s
  sizeLeMax := supportCoeffBound_39 N s
  sizeEq := supportCoeffBound_31 N s
  size_one := by
    rw [← monomial_zero_one]
    exact (supportCoeffLeSize N s 0 1).trans (by simpa using N.size_one)
/-- 估计 (N.mvPolyTrivSqZeroExt s).size (C r) 的上界。 -/ private lemma sizeBound_38 (N : SizeSizeZeroSizeOneSizeZeroData R) (s : ℕ) (r : R) :
    (N.mvPolyTrivSqZeroExt s).size (C r) ≤ N.size r := by
  rw [← monomial_zero_left]
  exact (supportCoeffLeSize N s 0 r).trans (by simp)
/-- 以 s 作为左端的上界。 -/ private lemma sizeLeS (N : SizeSizeZeroSizeOneSizeZeroData R) (s : ℕ) : (N.mvPolyTrivSqZeroExt s).size (X : R[X]) ≤ s := by
  rw [← monomial_one_one_eq_X]
  exact (supportCoeffLeSize N s 1 1).trans (by simpa using Nat.mul_le_mul_right s N.size_one)
/-- 估计 S.size (resultant f g m n) 的上界。 -/ private lemma sizeLeFactorial {A : Type} [CommRing A] (S : SizeSizeZeroSizeOneSizeZeroData A) (f g : A[X]) (m n FAux KerIsOfFinAddOrderRangeKerData : ℕ)
    (hf : ∀ k, S.size (f.coeff k) ≤ FAux) (hg : ∀ k, S.size (g.coeff k) ≤ KerIsOfFinAddOrderRangeKerData) :
    S.size (resultant f g m n) ≤ (m + n).factorial * (KerIsOfFinAddOrderRangeKerData ^ m * FAux ^ n) := by
  have htermA : ∀ p : Equiv.Perm (Fin (m + n)),
      S.size (Equiv.Perm.sign p • ∏ i, sylvester f g m n (p i) i) ≤ KerIsOfFinAddOrderRangeKerData ^ m * FAux ^ n := by
    intro p
    rw [S.sizeEq_22]
    refine (S.sizeBound_9 _ _).trans ?_
    rw [Fin.prod_univ_add]
    refine Nat.mul_le_mul ?_ ?_
    · calc _ ≤ ∏ _i : Fin m, KerIsOfFinAddOrderRangeKerData := Finset.prod_le_prod fun i _ => ?_
        _ = KerIsOfFinAddOrderRangeKerData ^ m := by simp
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hg _
      · rw [S.size_zero]; exact Nat.zero_le _
    · calc _ ≤ ∏ _i : Fin n, FAux := Finset.prod_le_prod fun i _ => ?_
        _ = FAux ^ n := by simp
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hf _
      · rw [S.size_zero]; exact Nat.zero_le _
  rw [resultant, Matrix.det_apply]
  refine (S.sizeBound_5 _ _).trans ?_
  calc _ ≤ ∑ _p : Equiv.Perm (Fin (m + n)), KerIsOfFinAddOrderRangeKerData ^ m * FAux ^ n := Finset.sum_le_sum fun p _ => htermA p
    _ = _ := by simp [Finset.card_univ, Fintype.card_perm]
/-- 以 n * ∑ m, e m 作为左端的上界。 -/ private lemma hasseDerivLeSum {A : Type} [CommRing A] {n : ℕ} (g : A[X])
    (e : Fin n → ℕ) (hg : g.natDegree ≤ n) :
    (∏ m : Fin n, hasseDeriv m g ^ e m).natDegree ≤ n * ∑ m, e m := by
  refine (natDegree_prod_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => natDegree_pow_le.trans ?_
  calc e m * (hasseDeriv m g).natDegree ≤ e m * n :=
        Nat.mul_le_mul_left _ ((natDegree_hasseDeriv_le _ _).trans (by omega))
    _ = n * e m := mul_comm _ _
/-- 给出 polynomialAux_39 的计算公式。 -/ private lemma prodEq_168 {Ω : Type} [Field Ω] {n : ℕ} (b : ℕ) (a : Ω) (x : Fin n → Ω)
    (e : Fin n → ℕ) (hb : n * ∑ m, e m ≤ b) : polynomialAux_39 b (polynomialAux_23 a x) e =
      C (a ^ b) * ∏ i, (1 - X * C (∏ m : Fin n, polynomialHasseDeriv a x m i ^ e m)) := by
  have hdegAux : (polynomialAux_23 a x).natDegree ≤ n := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have hn : (1 - C X * (∏ m : Fin n, hasseDeriv m (polynomialAux_23 a x) ^ e m).map
      (C : Ω →+* Polynomial Ω)).natDegree ≤ b := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans ?_)
    exact (hasseDerivLeSum _ e hdegAux).trans hb
  unfold polynomialAux_39
  set h := (1 - C X * (∏ m : Fin n, hasseDeriv m (polynomialAux_23 a x) ^ e m).map
    (C : Ω →+* Polynomial Ω)) with hh
  have hmapAux : (polynomialAux_23 a x).map (C : Ω →+* Polynomial Ω) = C (C a) * ∏ i, (X - C (C (x i))) := by
    simp [polynomialAux_23, Polynomial.map_prod]
  have hmonAux : (∏ i : Fin n, (X - C (C (x i) : Polynomial Ω))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have hprodA := resultant_prod_left Finset.univ
    (fun i : Fin n => X - C (C (x i) : Polynomial Ω)) h b (by simp) hn
  rw [hmonAux] at hprodA
  rw [hmapAux, resultant_C_mul_left, hprodA, C_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hn, hh]
  simp [eval_prod, polynomialHasseDeriv, Polynomial.eval_map, Polynomial.eval₂_at_apply]
/-- 给出 polynomialAux_39 b (g.map φ) e 的等价表达式。 -/ private lemma mapRingHomUnfoldEq {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (b : ℕ) (g : Polynomial R) (e : Fin n → ℕ) :
    polynomialAux_39 b (g.map φ) e = (polynomialAux_39 b g e).map φ := by
  rw [show (polynomialAux_39 b g e).map φ = mapRingHom φ (polynomialAux_39 b g e) from rfl]
  unfold polynomialAux_39
  rw [← resultant_map_map]
  congr 1
  · rw [Polynomial.map_map, Polynomial.map_map, mapRingHom_comp_C]
  · simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      coe_mapRingHom, Polynomial.map_X, Polynomial.map_map, mapRingHom_comp_C,
      Polynomial.map_prod, Polynomial.map_pow, hasseDeriv_map]
/-- 以 ((b + 1) * (4 ^ b * t ^ b)) ^ b 作为左端的上界。 -/ private lemma mvPolyLePow_16 {γ : Type} {n b : ℕ} (t : ℕ) (ht : 1 ≤ t)
    (g : Polynomial (MvPolynomial γ ℤ)) (e : Fin n → ℕ) (he : ∑ m, e m ≤ b)
    (hg : NatDegreeBddDegreeCond b g) (k : ℕ) :
    (mvPolyAux_105 t).size ((∏ m : Fin n, hasseDeriv m g ^ e m).coeff k) ≤
      ((b + 1) * (4 ^ b * t ^ b)) ^ b := by
  set T := (mvPolyAux_105 (γ := γ) t).mvPolyTrivSqZeroExt 1
  have hA : 0 < (b + 1) * (4 ^ b * t ^ b) := by positivity
  have hD : ∀ m : ℕ, T.size (hasseDeriv m g) ≤ (b + 1) * (4 ^ b * t ^ b) := by
    intro m
    have hsub : (hasseDeriv m g).support ⊆ Finset.range (b + 1) :=
      supp_subset_range_natDegree_succ.trans (Finset.range_subset_range.mpr (by
        have := natDegree_hasseDeriv_le g m; have := hg.1; omega))
    change supportCoeff_21 (mvPolyAux_105 t).size 1 (hasseDeriv m g) ≤ _
    rw [supportCoeffEqSize (mvPolyAux_105 t) 1 hsub]
    calc _ ≤ ∑ _k ∈ Finset.range (b + 1), 4 ^ b * t ^ b := Finset.sum_le_sum fun k _ => by
          rw [one_pow, mul_one]; exact mvPolyLePow_20 t b ht g hg m k
      _ = _ := by simp
  calc _ = (mvPolyAux_105 t).size ((∏ m : Fin n, hasseDeriv m g ^ e m).coeff k) * 1 ^ k := by
        rw [one_pow, mul_one]
    _ ≤ T.size (∏ m : Fin n, hasseDeriv m g ^ e m) := sizeLeSupportCoeff_2 (mvPolyAux_105 t) 1 _ k
    _ ≤ ∏ m : Fin n, T.size (hasseDeriv m g ^ e m) := T.sizeBound_9 _ _
    _ ≤ ∏ m : Fin n, ((b + 1) * (4 ^ b * t ^ b)) ^ e m := Finset.prod_le_prod fun m _ =>
        (T.sizeBound_7 _ _).trans (Nat.pow_le_pow_left (hD m) _)
    _ = ((b + 1) * (4 ^ b * t ^ b)) ^ ∑ m, e m := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right hA he
/-- 证明给定的阶乘界。 -/ private lemma mvPolyLeFactorial_3 {γ : Type} {n b : ℕ} (g : Polynomial (MvPolynomial γ ℤ))
    (e : Fin n → ℕ) (he : ∑ m, e m ≤ b) (hg : NatDegreeBddDegreeCond b g) (t s : ℕ) (ht : 1 ≤ t)
    (hs : 1 ≤ s) : ((mvPolyAux_105 t).mvPolyTrivSqZeroExt s).size (polynomialAux_39 b g e) ≤
      (n + b).factorial *
        ((2 * s * ((b + 1) * (4 ^ b * t ^ b)) ^ b) ^ n * (2 ^ b * t ^ b) ^ b) := by
  set S := (mvPolyAux_105 (γ := γ) t).mvPolyTrivSqZeroExt s
  set A := (b + 1) * (4 ^ b * t ^ b)
  have hA : 0 < A := by positivity
  unfold polynomialAux_39
  refine sizeLeFactorial S _ _ n b _ _ (fun k => ?_) (fun k => ?_)
  · rw [Polynomial.coeff_map]
    exact (sizeBound_38 (mvPolyAux_105 t) s _).trans (mvPolyLePow_21 t b ht _ (hg.2 k))
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    have h1 : S.size ((1 : Polynomial (Polynomial (MvPolynomial γ ℤ))).coeff k) ≤ 1 := by
      rw [Polynomial.coeff_one]
      split_ifs
      · exact S.size_one
      · rw [S.size_zero]; exact Nat.zero_le _
    have h2 : S.size (X * C ((∏ m : Fin n, hasseDeriv m g ^ e m).coeff k)) ≤ s * A ^ b :=
      (S.sizeEq _ _).trans (Nat.mul_le_mul (sizeLeS (mvPolyAux_105 t) s)
        ((sizeBound_38 (mvPolyAux_105 t) s _).trans (mvPolyLePow_16 t ht g e he hg k)))
    have hX : 1 ≤ s * A ^ b := Nat.mul_le_mul hs (Nat.one_le_pow _ _ hA)
    calc _ ≤ 1 + s * A ^ b := (S.sizeEq_3 _ _).trans (Nat.add_le_add h1 h2)
      _ ≤ 2 * (s * A ^ b) := by omega
      _ = 2 * s * A ^ b := (mul_assoc _ _ _).symm
/-- 以 2 ^ (9 * b ^ 3) 作为左端的上界。 -/ private lemma sizeLeTower (n b : ℕ) (hn : n ≤ b) :
    (n + b).factorial * ((2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b) ≤ 2 ^ (9 * b ^ 3) := by
  have h1 : (n + b).factorial ≤ 2 ^ ((n + b) * (n + b)) :=
    calc (n + b).factorial ≤ (n + b) ^ (n + b) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (n + b)) ^ (n + b) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = _ := (pow_mul _ _ _).symm
  have h2 : (b + 1) * 4 ^ b ≤ 2 ^ (3 * b) :=
    calc (b + 1) * 4 ^ b ≤ 2 ^ b * 4 ^ b := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
      _ = 2 ^ (3 * b) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
  have h3 : (2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b ≤ 2 ^ ((3 * b * b + 1) * n + b * b) :=
    calc _ ≤ (2 * (2 ^ (3 * b)) ^ b) ^ n * (2 ^ b) ^ b :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)) _)
      _ = _ := by ring
  have h4 : (n + b) * (n + b) + ((3 * b * b + 1) * n + b * b) ≤ 9 * b ^ 3 := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; have : n = 0 := by omega
      subst this; simp
    · have e1 : n * n ≤ b * b := Nat.mul_le_mul hn hn
      have e2 : n * b ≤ b * b := Nat.mul_le_mul_right _ hn
      have e3A : b * b * n ≤ b * b * b := Nat.mul_le_mul_left _ hn
      have e4 : b * b ≤ b * b * b := Nat.le_mul_of_pos_right _ hb
      have e5 : b ≤ b * b := Nat.le_mul_of_pos_right _ hb
      nlinarith
  calc _ ≤ 2 ^ ((n + b) * (n + b)) * 2 ^ ((3 * b * b + 1) * n + b * b) := Nat.mul_le_mul h1 h3
    _ = 2 ^ ((n + b) * (n + b) + ((3 * b * b + 1) * n + b * b)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (9 * b ^ 3) := Nat.pow_le_pow_right (by norm_num) h4
/-- 展开得两侧 F 的值相同。 -/ private lemma dist53 (F c s t n b : ℕ) :
    F * ((2 * s * (c * (4 ^ b * t ^ b)) ^ b) ^ n * (2 ^ b * t ^ b) ^ b) =
      F * ((2 * (c * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b) * (s ^ n * t ^ (b * b * n + b * b)) := by
  ring
/-- 证明 (polynomialAux_39 b g e).natDegree ≤ n。 -/ private lemma natDegreeLeN_16 {γ : Type} {n b : ℕ} (g : Polynomial (MvPolynomial γ ℤ))
    (e : Fin n → ℕ) (he : ∑ m, e m ≤ b) (hg : NatDegreeBddDegreeCond b g) :
    (polynomialAux_39 b g e).natDegree ≤ n := by
  set K := (n + b).factorial * ((2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b)
  have hK : 0 < K := by positivity
  have hbound := mvPolyLeFactorial_3 g e he hg 1 (K + 1) le_rfl (by omega)
  rw [dist53, one_pow, mul_one] at hbound
  change _ ≤ K * (K + 1) ^ n at hbound
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_contra hNeA
  have hw : (K + 1) ^ k ≤ ((mvPolyAux_105 1).mvPolyTrivSqZeroExt (K + 1)).size (polynomialAux_39 b g e) :=
    calc (K + 1) ^ k ≤ (mvPolyAux_105 1).size ((polynomialAux_39 b g e).coeff k) * (K + 1) ^ k :=
          Nat.le_mul_of_pos_left _ (oneLeMvPoly_2 1 le_rfl _ hNeA)
      _ ≤ _ := sizeLeSupportCoeff_2 (mvPolyAux_105 1) (K + 1) _ k
  have h4 : (K + 1) ^ (n + 1) ≤ (K + 1) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : K * (K + 1) ^ n < (K + 1) ^ (n + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self K) (pow_pos (by omega) _)
  omega
/-- 证明总次数与系数绝对值之和的界。 -/ private lemma boundedDegreeCoeff_4 {γ : Type} {n b : ℕ} (g : Polynomial (MvPolynomial γ ℤ))
    (e : Fin n → ℕ) (hn : n ≤ b) (he : ∑ m, e m ≤ b) (hg : NatDegreeBddDegreeCond b g) (k : ℕ) :
    BddDegA (9 * b ^ 3) ((polynomialAux_39 b g e).coeff k) := by
  set K := (n + b).factorial * ((2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b)
  have hK : 0 < K := by positivity
  have hcoeff : ∀ t, 1 ≤ t → (mvPolyAux_105 t).size ((polynomialAux_39 b g e).coeff k) ≤
      K * t ^ (b * b * n + b * b) := by
    intro t ht
    have hbound := mvPolyLeFactorial_3 g e he hg t 1 ht le_rfl
    rw [dist53, one_pow, one_mul] at hbound
    change _ ≤ K * t ^ (b * b * n + b * b) at hbound
    have h := sizeLeSupportCoeff_2 (mvPolyAux_105 t) 1 (polynomialAux_39 b g e) k
    rw [one_pow, mul_one] at h
    exact h.trans hbound
  refine ⟨?_, ?_⟩
  · unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun β hβ => ?_
    have hw := supportCoeffBound_61 sizeNatAbs (sumAux_16 (K + 1)) oneLeSize_3 hβ
    have h3 : (K + 1) ^ (β.sum fun _ e => e) ≤ K * (K + 1) ^ (b * b * n + b * b) :=
      hw.trans (hcoeff (K + 1) (by omega))
    have h6Aux : (β.sum fun _ e => e) ≤ b * b * n + b * b := by
      by_contra hlt
      have h4 : (K + 1) ^ (b * b * n + b * b + 1) ≤ (K + 1) ^ (β.sum fun _ e => e) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h5 : K * (K + 1) ^ (b * b * n + b * b) < (K + 1) ^ (b * b * n + b * b + 1) := by
        rw [pow_succ, mul_comm]
        exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self K) (pow_pos (by omega) _)
      omega
    have e3A : b * b * n ≤ b * b * b := Nat.mul_le_mul_left _ hn
    have e4 : b * b ≤ b * b * b := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · simp [hb]
      · exact Nat.le_mul_of_pos_right _ hb
    exact h6Aux.trans (by nlinarith)
  · have h := hcoeff 1 le_rfl
    have e2 : ∑ a ∈ ((polynomialAux_39 b g e).coeff k).support,
        (((polynomialAux_39 b g e).coeff k).coeff a).natAbs =
          (mvPolyAux_105 1).size ((polynomialAux_39 b g e).coeff k) := by
      simp [mvPolyAux_105, SizeSizeZeroSizeOneSizeZeroData.lift, supportCoeff_34, sizeNatAbs, sumAux_16]
    rw [e2]
    calc _ ≤ K * 1 ^ (b * b * n + b * b) := h
      _ = K := by rw [one_pow, mul_one]
      _ ≤ 2 ^ (9 * b ^ 3) := sizeLeTower n b hn
/-- 逐项验证 PolyPolyCond 所需的条件。 -/ theorem prodEq_37 : PolyPolyCond :=
  ⟨fun _ _ _ b a x e _ hb => prodEq_168 b a x e hb,
    fun _ _ _ _ φ _ b g e => mapRingHomUnfoldEq φ b g e,
    fun _ _ _ g e hn he hg =>
      ⟨natDegreeLeN_16 g e he hg, boundedDegreeCoeff_4 g e hn he hg⟩⟩
end Arithmetic.V.SharpForm
end
end

/- P.M40542 -/
section
namespace Arithmetic.One
open Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.Variants.TowerComparisons
/-- 证明条件 ChainValid。 -/ theorem unfoldPassHcalcCard (a : ℕ) : ChainValid (exLogCard a 7) (ModelIsAdmissibleCond_2 a) :=
  bGtCardMembership arithmeticAux_17 succIterateSuccApply hstepAevalHstepHsize unfoldPass hcalcCard_3
    hstepWide hstepNumBound trueGtMerge powBoundArith addBoundSuccPos
    hstepLogBound liftHstep clearElim AbcPoly.cardCondArith_2 blockSizeAux
    (WittTaylorExpansion.aevalEq_54 arithmeticSubmodMatrix) WittVan.elim etaleLamElim FinitePlaceCoreTheory.supportFinitePlace a
/-- 证明条件 NumFieldCardCond a (exLogCard a i)。 -/ theorem arithmeticArith_4 {i : ℕ} (hi : 8 ≤ i) (a : ℕ) : NumFieldCardCond a (exLogCard a i) :=
  oneGateBGt (modelAux_12 MatFld.arithmeticOne_4) UniformlyEncardCond.monotoneWittVector boundedDegree_2 arithmeticAux_17 arithmeticSubmodMatrix_7 aevalCoeff
    evalEqAevalCoeff (fun a => arithmeticAux_32 (UniformEffectiveAlgebra.bGtHeight arithmeticAux_17) a Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond.hdownHliftIdealSpan MvPolyPolyRootClsData.unfoldMvPoly
      MvPolyPolyRootClsData.unfoldHunit) unfoldPassHcalcCard hi a
/-- 由 smLeSum 推出 NumFieldRelativeInequalityAt。 -/ theorem integerSimpleLeRfl : NumFieldRelativeInequalityAt := L2Pt.integerSimple.smLeSum arithmeticAux_17 expSymConstantZero (arithmeticArith_4 le_rfl)
/-- 逐一检验参数所需的条件。 -/ theorem firstProj : (∀ d n : ℕ, AbcStatement.SharpInequalityAt d (1 / (n + 1)) (abcStatementSharpInequalityAll d n)) ∧ AbcStatement.SharpInequalityAtTowerCond :=
  L2Pt.abcStatementSharpInequalityAt_2 arithmeticAux_17 (arithmeticArith_4 le_rfl) SymbolBound.rangeCoeff_2 aevalDerivationLeRfl submoduleMatrix.NumberFieldSide.abcStatementLtLog
end Arithmetic.One
/-- 证明条件 AbcStatement.SharpInequalityAllDegrees。 -/ theorem Arithmetic.abcStatementSharpInequalityAll : AbcStatement.SharpInequalityAllDegrees := Arithmetic.One.firstProj.2
end

end
