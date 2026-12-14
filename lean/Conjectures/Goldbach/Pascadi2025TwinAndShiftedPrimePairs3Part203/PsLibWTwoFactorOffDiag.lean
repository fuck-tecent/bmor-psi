import Mathlib
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibWTwoFactorCrossV

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.TwoFactorOffDiag
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset BigOperators
open scoped FourierTransform ComplexConjugate Classical

namespace WeakChen17693

/-! ### Part 1: Two-Kernel Smooth Incomplete Kloosterman Bound on Squarefree Moduli -/

lemma nat_mod_eq_imp_int_sub_dvd {a b d : ℕ} (h : a % d = b % d) :
    (d : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
  refine ⟨((a / d : ℕ) : ℤ) - ((b / d : ℕ) : ℤ), ?_⟩
  have ha : (d : ℤ) * ((a / d : ℕ) : ℤ) + ((a % d : ℕ) : ℤ) = (a : ℤ) := by
    exact_mod_cast Nat.div_add_mod a d
  have hb : (d : ℤ) * ((b / d : ℕ) : ℤ) + ((b % d : ℕ) : ℤ) = (b : ℤ) := by
    exact_mod_cast Nat.div_add_mod b d
  rw [h] at ha
  linarith

/-- Two-kernel `weightKernel * star weightKernel` incomplete Kloosterman AP bound
on `Finset.range L` for any squarefree modulus `q`. -/
lemma smooth_pair_weightKernel_kloosterman_ap_range_le :
    ∃ C_wk2 : ℝ, 0 < C_wk2 ∧
    ∀ (q L k : ℕ) [NeZero q], Squarefree q →
      ∀ (b A : ℤ) (α₁ β₁ α₂ β₂ k_u b_u : ℝ),
        L ≤ q / Nat.gcd k q →
        ‖∑ t ∈ (Finset.range L).filter
              (fun t : ℕ => IsUnit (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q)),
            SwitchSqrt.weightKernel α₁ β₁ (k_u * (t : ℝ) + b_u) *
              star (SwitchSqrt.weightKernel α₂ β₂ (k_u * (t : ℝ) + b_u)) *
              SwitchSqrt.eC (((A : ℝ) *
                (((((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℝ)) / (q : ℝ))‖ ≤
          C_wk2 * (1 + |α₁| + |β₁|) ^ 2 * (1 + |α₂| + |β₂|) ^ 2 *
            ((Nat.divisors q).card : ℝ) *
            Real.sqrt ((Nat.gcd A.natAbs q : ℝ) * (q : ℝ)) *
            (2 * Real.log (q : ℝ) + 6) := by
  obtain ⟨C_F, hCF, hFsep⟩ := SwitchSqrt.weightKernel_fourier_separation
  refine ⟨C_F ^ 2, by positivity, ?_⟩
  intro q L k hq_nz hq_sq b A α₁ β₁ α₂ β₂ k_u b_u hL_le
  obtain ⟨hInt1, hL1_1, _, hInv1⟩ := hFsep α₁ β₁
  obtain ⟨hInt2, hL1_2, _, hInv2⟩ := hFsep α₂ β₂
  set Tset := (Finset.range L).filter
    (fun t : ℕ => IsUnit (((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q))
  set B_kl : ℝ := ((Nat.divisors q).card : ℝ) *
    Real.sqrt ((Nat.gcd A.natAbs q : ℝ) * (q : ℝ)) * (2 * Real.log (q : ℝ) + 6)
  have hB_nn : 0 ≤ B_kl := by
    dsimp only [B_kl]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (by linarith)
  let tail1 (t : ℕ) : ℂ :=
    star (SwitchSqrt.weightKernel α₂ β₂ (k_u * (t : ℝ) + b_u)) *
      SwitchSqrt.eC (((A : ℝ) *
        (((((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℝ)) / (q : ℝ))
  have hint1_t : ∀ t ∈ Tset,
      MeasureTheory.Integrable (fun ξ₁ : ℝ =>
        (𝓕 (SwitchSqrt.weightKernel α₁ β₁) ξ₁ * SwitchSqrt.eC (ξ₁ * (k_u * (t : ℝ) + b_u))) *
          tail1 t) := by
    intro t _
    have hc1 : Continuous (fun ξ₁ : ℝ => SwitchSqrt.eC (ξ₁ * (k_u * (t : ℝ) + b_u))) := by
      unfold SwitchSqrt.eC; fun_prop
    have hmeas : MeasureTheory.AEStronglyMeasurable
        (fun ξ₁ : ℝ =>
          (𝓕 (SwitchSqrt.weightKernel α₁ β₁) ξ₁ * SwitchSqrt.eC (ξ₁ * (k_u * (t : ℝ) + b_u))) *
            tail1 t) MeasureTheory.volume :=
      (hInt1.aestronglyMeasurable.mul hc1.aestronglyMeasurable).mul
        MeasureTheory.aestronglyMeasurable_const
    refine (hInt1.norm.mul_const ‖tail1 t‖).mono' hmeas (Filter.Eventually.of_forall fun ξ₁ => ?_)
    rw [norm_mul, norm_mul, SwitchSqrt.norm_eC, mul_one]
  have hswap1 :
      (∑ t ∈ Tset, SwitchSqrt.weightKernel α₁ β₁ (k_u * (t : ℝ) + b_u) * tail1 t) =
      ∫ ξ₁ : ℝ, (𝓕 (SwitchSqrt.weightKernel α₁ β₁) ξ₁ * SwitchSqrt.eC (ξ₁ * b_u)) *
        ∑ t ∈ Tset, SwitchSqrt.eC ((ξ₁ * k_u) * (t : ℝ)) * tail1 t := by
    have h1 : (∑ t ∈ Tset, SwitchSqrt.weightKernel α₁ β₁ (k_u * (t : ℝ) + b_u) * tail1 t) =
        ∑ t ∈ Tset, ∫ ξ₁ : ℝ,
          (𝓕 (SwitchSqrt.weightKernel α₁ β₁) ξ₁ * SwitchSqrt.eC (ξ₁ * (k_u * (t : ℝ) + b_u))) *
            tail1 t := by
      apply Finset.sum_congr rfl; intro t _
      rw [hInv1 (k_u * (t : ℝ) + b_u), ← MeasureTheory.integral_mul_const]
    rw [h1, ← integral_finset_sum_eC Tset _ hint1_t]
    congr 1; funext ξ₁
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t _
    have heq : ξ₁ * (k_u * (t : ℝ) + b_u) = ξ₁ * b_u + (ξ₁ * k_u) * (t : ℝ) := by ring
    rw [heq, SwitchSqrt.eC_add]
    generalize 𝓕 (SwitchSqrt.weightKernel α₁ β₁) ξ₁ = F1
    generalize SwitchSqrt.eC (ξ₁ * b_u) = E1
    generalize SwitchSqrt.eC (ξ₁ * k_u * (t : ℝ)) = E2
    generalize tail1 t = T1
    ring
  have hinner_xi1 : ∀ ξ₁ : ℝ,
      ‖∑ t ∈ Tset, SwitchSqrt.eC ((ξ₁ * k_u) * (t : ℝ)) * tail1 t‖ ≤
      C_F * (1 + |α₂| + |β₂|) ^ 2 * B_kl := by
    intro ξ₁
    rw [← norm_star]
    let kloosNeg (t : ℕ) : ℂ :=
      SwitchSqrt.eC ((((-A : ℤ) : ℝ) *
        (((((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℝ)) / (q : ℝ))
    have hstar_eq :
        star (∑ t ∈ Tset, SwitchSqrt.eC ((ξ₁ * k_u) * (t : ℝ)) * tail1 t) =
        ∑ t ∈ Tset, SwitchSqrt.weightKernel α₂ β₂ (k_u * (t : ℝ) + b_u) *
          (SwitchSqrt.eC ((-ξ₁ * k_u) * (t : ℝ)) * kloosNeg t) := by
      rw [star_sum]
      apply Finset.sum_congr rfl; intro t _
      dsimp only [tail1, kloosNeg]
      rw [star_mul', star_mul', star_star]
      have hs1 : star (SwitchSqrt.eC ((ξ₁ * k_u) * (t : ℝ))) =
          SwitchSqrt.eC ((-ξ₁ * k_u) * (t : ℝ)) := by
        change (starRingEnd ℂ) (SwitchSqrt.eC ((ξ₁ * k_u) * (t : ℝ))) = _
        rw [SwitchSqrt.star_eC]
        congr 1; ring
      have hs2 : star (SwitchSqrt.eC (((A : ℝ) *
            (((((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℝ)) / (q : ℝ))) =
          SwitchSqrt.eC ((((-A : ℤ) : ℝ) *
            (((((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℝ)) / (q : ℝ)) := by
        change (starRingEnd ℂ) _ = _
        rw [SwitchSqrt.star_eC]
        congr 1; push_cast; ring
      rw [hs1, hs2]
      generalize SwitchSqrt.weightKernel α₂ β₂ (k_u * (t : ℝ) + b_u) = W2
      generalize SwitchSqrt.eC ((-ξ₁ * k_u) * (t : ℝ)) = E1
      generalize SwitchSqrt.eC ((((-A : ℤ) : ℝ) *
        (((((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℝ)) / (q : ℝ)) = E2
      ring
    rw [hstar_eq]
    have hint2_t : ∀ t ∈ Tset,
        MeasureTheory.Integrable (fun ξ₂ : ℝ =>
          (𝓕 (SwitchSqrt.weightKernel α₂ β₂) ξ₂ * SwitchSqrt.eC (ξ₂ * (k_u * (t : ℝ) + b_u))) *
            (SwitchSqrt.eC ((-ξ₁ * k_u) * (t : ℝ)) * kloosNeg t)) := by
      intro t _
      have hc2 : Continuous (fun ξ₂ : ℝ => SwitchSqrt.eC (ξ₂ * (k_u * (t : ℝ) + b_u))) := by
        unfold SwitchSqrt.eC; fun_prop
      have hmeas : MeasureTheory.AEStronglyMeasurable
          (fun ξ₂ : ℝ =>
            (𝓕 (SwitchSqrt.weightKernel α₂ β₂) ξ₂ * SwitchSqrt.eC (ξ₂ * (k_u * (t : ℝ) + b_u))) *
              (SwitchSqrt.eC ((-ξ₁ * k_u) * (t : ℝ)) * kloosNeg t)) MeasureTheory.volume :=
        ((hInt2.aestronglyMeasurable.mul hc2.aestronglyMeasurable).mul
          MeasureTheory.aestronglyMeasurable_const)
      refine hInt2.mono hmeas (Filter.Eventually.of_forall fun ξ₂ => ?_)
      dsimp only [kloosNeg]
      rw [norm_mul, norm_mul, norm_mul, SwitchSqrt.norm_eC, SwitchSqrt.norm_eC,
        SwitchSqrt.norm_eC, mul_one, mul_one, mul_one]
    have hswap2 :
        (∑ t ∈ Tset, SwitchSqrt.weightKernel α₂ β₂ (k_u * (t : ℝ) + b_u) *
          (SwitchSqrt.eC ((-ξ₁ * k_u) * (t : ℝ)) * kloosNeg t)) =
        ∫ ξ₂ : ℝ, (𝓕 (SwitchSqrt.weightKernel α₂ β₂) ξ₂ * SwitchSqrt.eC (ξ₂ * b_u)) *
          ∑ t ∈ Tset, SwitchSqrt.eC (((ξ₂ - ξ₁) * k_u) * (t : ℝ)) * kloosNeg t := by
      have h1 : (∑ t ∈ Tset, SwitchSqrt.weightKernel α₂ β₂ (k_u * (t : ℝ) + b_u) *
            (SwitchSqrt.eC ((-ξ₁ * k_u) * (t : ℝ)) * kloosNeg t)) =
          ∑ t ∈ Tset, ∫ ξ₂ : ℝ,
            (𝓕 (SwitchSqrt.weightKernel α₂ β₂) ξ₂ * SwitchSqrt.eC (ξ₂ * (k_u * (t : ℝ) + b_u))) *
              (SwitchSqrt.eC ((-ξ₁ * k_u) * (t : ℝ)) * kloosNeg t) := by
        apply Finset.sum_congr rfl; intro t _
        rw [hInv2 (k_u * (t : ℝ) + b_u), ← MeasureTheory.integral_mul_const]
      rw [h1, ← integral_finset_sum_eC Tset _ hint2_t]
      congr 1; funext ξ₂
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t _
      have he1 : ξ₂ * (k_u * (t : ℝ) + b_u) = ξ₂ * b_u + (ξ₂ * k_u) * (t : ℝ) := by ring
      have he2 : ((ξ₂ - ξ₁) * k_u) * (t : ℝ) = (ξ₂ * k_u) * (t : ℝ) + (-ξ₁ * k_u) * (t : ℝ) := by
        ring
      rw [he1, he2, SwitchSqrt.eC_add, SwitchSqrt.eC_add]
      generalize 𝓕 (SwitchSqrt.weightKernel α₂ β₂) ξ₂ = F2
      generalize SwitchSqrt.eC (ξ₂ * b_u) = E1
      generalize SwitchSqrt.eC (ξ₂ * k_u * (t : ℝ)) = E2
      generalize SwitchSqrt.eC (-ξ₁ * k_u * (t : ℝ)) = E3
      generalize kloosNeg t = K2
      ring
    rw [hswap2]
    calc ‖∫ ξ₂ : ℝ, (𝓕 (SwitchSqrt.weightKernel α₂ β₂) ξ₂ * SwitchSqrt.eC (ξ₂ * b_u)) *
            ∑ t ∈ Tset, SwitchSqrt.eC (((ξ₂ - ξ₁) * k_u) * (t : ℝ)) * kloosNeg t‖
        ≤ ∫ ξ₂ : ℝ, ‖(𝓕 (SwitchSqrt.weightKernel α₂ β₂) ξ₂ * SwitchSqrt.eC (ξ₂ * b_u)) *
            ∑ t ∈ Tset, SwitchSqrt.eC (((ξ₂ - ξ₁) * k_u) * (t : ℝ)) * kloosNeg t‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ ξ₂ : ℝ, ‖𝓕 (SwitchSqrt.weightKernel α₂ β₂) ξ₂‖ * B_kl := by
          refine MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (hInt2.norm.mul_const B_kl)
            (Filter.Eventually.of_forall fun ξ₂ => ?_)
          dsimp only
          rw [norm_mul, norm_mul, SwitchSqrt.norm_eC, mul_one]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          have hkl := incomplete_kloosterman_ap_squarefree_le q L k hq_sq b (-A)
            ((ξ₂ - ξ₁) * k_u) hL_le
          rwa [Int.natAbs_neg] at hkl
      _ = (∫ ξ₂ : ℝ, ‖𝓕 (SwitchSqrt.weightKernel α₂ β₂) ξ₂‖) * B_kl :=
          MeasureTheory.integral_mul_const _ _
      _ ≤ (C_F * (1 + |α₂| + |β₂|) ^ 2) * B_kl :=
          mul_le_mul_of_nonneg_right hL1_2 hB_nn
      _ = C_F * (1 + |α₂| + |β₂|) ^ 2 * B_kl := by ring
  have houter_eq :
      (∑ t ∈ Tset,
        SwitchSqrt.weightKernel α₁ β₁ (k_u * (t : ℝ) + b_u) *
          star (SwitchSqrt.weightKernel α₂ β₂ (k_u * (t : ℝ) + b_u)) *
          SwitchSqrt.eC (((A : ℝ) *
            (((((k : ℤ) * (t : ℤ) + b : ℤ) : ZMod q)⁻¹).val : ℝ)) / (q : ℝ))) =
      ∑ t ∈ Tset, SwitchSqrt.weightKernel α₁ β₁ (k_u * (t : ℝ) + b_u) * tail1 t := by
    apply Finset.sum_congr rfl; intro t _; dsimp only [tail1]; rw [mul_assoc]
  rw [houter_eq, hswap1]
  set B2 : ℝ := C_F * (1 + |α₂| + |β₂|) ^ 2 * B_kl
  have hB2_nn : 0 ≤ B2 := by dsimp only [B2]; positivity
  calc ‖∫ ξ₁ : ℝ, (𝓕 (SwitchSqrt.weightKernel α₁ β₁) ξ₁ * SwitchSqrt.eC (ξ₁ * b_u)) *
          ∑ t ∈ Tset, SwitchSqrt.eC ((ξ₁ * k_u) * (t : ℝ)) * tail1 t‖
      ≤ ∫ ξ₁ : ℝ, ‖(𝓕 (SwitchSqrt.weightKernel α₁ β₁) ξ₁ * SwitchSqrt.eC (ξ₁ * b_u)) *
          ∑ t ∈ Tset, SwitchSqrt.eC ((ξ₁ * k_u) * (t : ℝ)) * tail1 t‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ ξ₁ : ℝ, ‖𝓕 (SwitchSqrt.weightKernel α₁ β₁) ξ₁‖ * B2 := by
        refine MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hInt1.norm.mul_const B2)
          (Filter.Eventually.of_forall fun ξ₁ => ?_)
        dsimp only
        rw [norm_mul, norm_mul, SwitchSqrt.norm_eC, mul_one]
        exact mul_le_mul_of_nonneg_left (hinner_xi1 ξ₁) (norm_nonneg _)
    _ = (∫ ξ₁ : ℝ, ‖𝓕 (SwitchSqrt.weightKernel α₁ β₁) ξ₁‖) * B2 :=
        MeasureTheory.integral_mul_const _ _
    _ ≤ (C_F * (1 + |α₁| + |β₁|) ^ 2) * B2 :=
        mul_le_mul_of_nonneg_right hL1_1 hB2_nn
    _ = C_F ^ 2 * (1 + |α₁| + |β₁|) ^ 2 * (1 + |α₂| + |β₂|) ^ 2 *
          ((Nat.divisors q).card : ℝ) *
          Real.sqrt ((Nat.gcd A.natAbs q : ℝ) * (q : ℝ)) *
          (2 * Real.log (q : ℝ) + 6) := by
        dsimp only [B2, B_kl]; ring

lemma zmod_isUnit_iff_coprime_abs (y : ℤ) (n : ℕ) :
    IsUnit (y : ZMod n) ↔ Nat.Coprime y.natAbs n := by
  rcases Int.eq_nat_or_neg y with ⟨m, rfl | rfl⟩
  · simpa only [Int.natAbs_natCast, Int.cast_natCast] using ZMod.isUnit_iff_coprime m n
  · have hneg : IsUnit (-(m : ZMod n)) ↔ IsUnit (m : ZMod n) := by
      simp only [isUnit_iff_exists_inv]
      exact ⟨fun ⟨b, hb⟩ => ⟨-b, by rw [← neg_mul_neg, neg_neg]; exact hb⟩,
             fun ⟨b, hb⟩ => ⟨-b, by rw [neg_mul_neg]; exact hb⟩⟩
    rw [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, hneg]
    exact ZMod.isUnit_iff_coprime m n

set_option maxHeartbeats 800000 in
lemma eC_zmodInvInt_neg {q : ℕ} (hq : 1 ≤ q) (A y : ℤ) (hu : IsUnit (y : ZMod q)) :
    let _ : NeZero q := ⟨by omega⟩
    SwitchSqrt.eC (((A : ℝ) * (zmodInvInt q (-y) : ℝ)) / (q : ℝ)) =
      SwitchSqrt.eC ((((-A : ℤ) : ℝ) * ((((y : ZMod q)⁻¹).val : ℕ) : ℝ)) / (q : ℝ)) := by
  let _ : NeZero q := ⟨by omega⟩
  rw [zmodInvInt_eq]
  set yz : ZMod q := (y : ZMod q)
  have huyz : IsUnit yz := hu
  have hu_neg : IsUnit (-yz) := by
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp huyz
    exact isUnit_iff_exists_inv.mpr ⟨-b, by rw [neg_mul_neg]; exact hb⟩
  have hcast_neg : ((-y : ℤ) : ZMod q) = -yz := by dsimp [yz]; rw [Int.cast_neg]
  rw [hcast_neg]
  set u1 : ℕ := ((-yz)⁻¹).val
  set u2 : ℕ := (yz⁻¹).val
  have hdvd : (q : ℤ) ∣ ((u1 : ℤ) + (u2 : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    apply huyz.mul_left_cancel
    rw [mul_zero, mul_add, ZMod.mul_inv_of_unit _ huyz]
    have h1 : (-yz) * ((-yz)⁻¹) = 1 := ZMod.mul_inv_of_unit _ hu_neg
    rw [neg_mul] at h1
    linear_combination -h1
  obtain ⟨z, hz⟩ := hdvd
  apply SwitchSqrt.eC_eq_of_int_sub (k := A * z)
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hzR : (u1 : ℝ) + (u2 : ℝ) = (q : ℝ) * (z : ℝ) := by exact_mod_cast hz
  push_cast
  field_simp [hqR]
  linear_combination (A : ℝ) * hzR

lemma le_of_norm_sum_filter_le {α : Type*} (s : Finset α) (P : α → Prop)
    (d1 d2 : DecidablePred P) (f : α → ℂ) {B : ℝ}
    (h : ‖∑ x ∈ @Finset.filter α P d2 s, f x‖ ≤ B) :
    ‖∑ x ∈ @Finset.filter α P d1 s, f x‖ ≤ B := by
  have heq : @Finset.filter α P d1 s = @Finset.filter α P d2 s := by
    ext x; simp only [Finset.mem_filter]
  rwa [heq]

set_option maxHeartbeats 800000 in
/-- Smooth `d₁` 2-kernel Kloosterman bound on `{d₁ ∈ Icc (D₁ / 2 + 1) D_hi : Odd d₁ ∧ Coprime d₁ M_cop}`
for linear argument `(r₁ : ℤ) + s * (d₁ : ℤ)` modulo squarefree `Q = M₃ * r₁`. -/
lemma smooth_d1_pair_kloosterman_Icc_le :
    ∃ C_sm2 : ℝ, 0 < C_sm2 ∧
    ∀ (D₁ D_hi M_cop M₃ r₁ : ℕ) (s A : ℤ) (α₁ β₁ α₂ β₂ : ℝ),
      4 ≤ D₁ → D_hi ≤ 3 * D₁ → 1 ≤ M_cop → 1 ≤ M₃ → Squarefree M₃ →
      r₁.Prime → 6 * D₁ < r₁ → Nat.Coprime M₃ r₁ →
      s ≠ 0 → s.natAbs < r₁ →
      let Q := M₃ * r₁
      ‖∑ d₁ ∈ (Finset.Icc (D₁ / 2 + 1) D_hi).filter
            (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ M_cop ∧
              IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q)),
          SwitchSqrt.weightKernel α₁ β₁ ((d₁ : ℝ) / (D₁ : ℝ)) *
            star (SwitchSqrt.weightKernel α₂ β₂ ((d₁ : ℝ) / (D₁ : ℝ))) *
            SwitchSqrt.eC (((A : ℝ) *
              (zmodInvInt Q ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q : ℝ))‖ ≤
        C_sm2 * (M_cop.divisors.card : ℝ) *
          (1 + |α₁| + |β₁|) ^ 2 * (1 + |α₂| + |β₂|) ^ 2 *
          ((Q.divisors.card : ℝ) *
            Real.sqrt ((Nat.gcd A.natAbs Q : ℝ) * (Q : ℝ)) *
            (2 * Real.log (Q : ℝ) + 6)) := by
  obtain ⟨C_wk2, hCwk2, hwk2⟩ := smooth_pair_weightKernel_kloosterman_ap_range_le
  refine ⟨2 * C_wk2, by positivity, ?_⟩
  intro D₁ D_hi M_cop M₃ r₁ s A α₁ β₁ α₂ β₂
    hD₁ hDhi hMcop hM₃ hM₃_sq hr₁ h6D_r1 hcop_M3_r1 hs_ne hs_lt Q
  have hQ_pos : 1 ≤ Q := Nat.mul_pos hM₃ hr₁.pos
  have hQ_sq : Squarefree Q :=
    Nat.squarefree_mul_iff.mpr ⟨hcop_M3_r1, hM₃_sq, hr₁.squarefree⟩
  let term_d1 (d₁ : ℕ) : ℂ :=
    SwitchSqrt.weightKernel α₁ β₁ ((d₁ : ℝ) / (D₁ : ℝ)) *
      star (SwitchSqrt.weightKernel α₂ β₂ ((d₁ : ℝ) / (D₁ : ℝ))) *
      SwitchSqrt.eC (((A : ℝ) *
        (zmodInvInt Q ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q : ℝ))
  set B_kl : ℝ := C_wk2 * (1 + |α₁| + |β₁|) ^ 2 * (1 + |α₂| + |β₂|) ^ 2 *
    ((Q.divisors.card : ℝ) *
      Real.sqrt ((Nat.gcd A.natAbs Q : ℝ) * (Q : ℝ)) *
      (2 * Real.log (Q : ℝ) + 6))
  have hB_nn : 0 ≤ B_kl := by
    dsimp only [B_kl]
    have hlog_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ_pos)
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hCwk2.le (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (by linarith))
  -- Prefix sum bound on Icc 1 N_hi for any N_hi ≤ 3 * D₁ and divisor e:
  have hprefix : ∀ (N_hi e : ℕ), N_hi ≤ 3 * D₁ →
      ‖∑ d₁ ∈ (Finset.Icc 1 N_hi).filter
          (fun d₁ : ℕ => Odd d₁ ∧ e ∣ d₁ ∧
            IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q)), term_d1 d₁‖ ≤ B_kl := by
    intro N_hi e hNhi
    set S_e := (Finset.Icc 1 N_hi).filter
      (fun d₁ : ℕ => Odd d₁ ∧ e ∣ d₁ ∧ IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q))
    by_cases hne : S_e.Nonempty
    · obtain ⟨d_wit, hd_wit⟩ := hne
      have hdw_f := Finset.mem_filter.mp hd_wit
      have hdw_I := Finset.mem_Icc.mp hdw_f.1
      have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos hdw_f.2.2.1 hdw_I.1
      have he_le : e ≤ 3 * D₁ := (Nat.le_of_dvd hdw_I.1 hdw_f.2.2.1).trans (hdw_I.2.trans hNhi)
      have he_odd : Odd e := by
        obtain ⟨k, hk⟩ := hdw_f.2.2.1
        exact (Nat.odd_mul.mp (hk ▸ hdw_f.2.1)).1
      set L_t := (N_hi + e) / (2 * e)
      have hLt_le : L_t ≤ 2 * D₁ := by
        dsimp only [L_t]
        refine (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr ?_
        nlinarith
      let ns : ℕ := s.natAbs
      have hns_pos : 1 ≤ ns := Int.natAbs_pos.mpr hs_ne
      have hns_lt : ns < r₁ := hs_lt
      set k_mod : ℕ := ns * (2 * e)
      have hk_cop_r1 : Nat.Coprime k_mod r₁ := by
        have hs_cop : Nat.Coprime ns r₁ :=
          (hr₁.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hns_pos hns_lt)).symm
        have h2_cop : Nat.Coprime 2 r₁ :=
          (hr₁.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega))).symm
        have he_cop : Nat.Coprime e r₁ :=
          (hr₁.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt he_pos (by omega))).symm
        exact hs_cop.mul_left (h2_cop.mul_left he_cop)
      have hLt_Q : L_t ≤ Q / Nat.gcd k_mod Q := by
        have hgcd_dvd_M3 : Nat.gcd k_mod Q ∣ M₃ := by
          have hdQ : Nat.gcd k_mod Q ∣ M₃ * r₁ := Nat.gcd_dvd_right k_mod Q
          have hcop_g_r1 : Nat.Coprime (Nat.gcd k_mod Q) r₁ :=
            Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left k_mod Q) hk_cop_r1
          exact hcop_g_r1.dvd_of_dvd_mul_right hdQ
        have hgcd_le_M3 : Nat.gcd k_mod Q ≤ M₃ := Nat.le_of_dvd hM₃ hgcd_dvd_M3
        have hgcd_pos : 1 ≤ Nat.gcd k_mod Q := Nat.gcd_pos_of_pos_right _ hQ_pos
        have hr1_le_div : r₁ ≤ Q / Nat.gcd k_mod Q := by
          refine (Nat.le_div_iff_mul_le hgcd_pos).mpr ?_
          calc r₁ * Nat.gcd k_mod Q ≤ r₁ * M₃ := Nat.mul_le_mul_left r₁ hgcd_le_M3
            _ = Q := mul_comm r₁ M₃
        calc L_t ≤ 2 * D₁ := hLt_le
          _ ≤ r₁ := by omega
          _ ≤ Q / Nat.gcd k_mod Q := hr1_le_div
      set k_u : ℝ := ((2 * e : ℕ) : ℝ) / (D₁ : ℝ)
      set b_u : ℝ := (e : ℝ) / (D₁ : ℝ)
      rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
      · have hs_eq : s = -(ns : ℤ) := by dsimp only [ns]; omega
        set b_mod : ℤ := ((ns * e : ℕ) : ℤ) - (r₁ : ℤ)
        have hlin : ∀ t : ℕ,
            (r₁ : ℤ) + s * (((2 * e) * t + e : ℕ) : ℤ) =
              -(((k_mod : ℤ) * (t : ℤ) + b_mod : ℤ)) := by
          intro t
          dsimp only [k_mod, b_mod]
          rw [hs_eq]; push_cast; ring
        have hbij :
            (∑ d₁ ∈ S_e, term_d1 d₁) =
            ∑ t ∈ (Finset.range L_t).filter
                (fun t : ℕ => IsUnit (((k_mod : ℤ) * (t : ℤ) + b_mod : ℤ) : ZMod Q)),
              SwitchSqrt.weightKernel α₁ β₁ (k_u * (t : ℝ) + b_u) *
                star (SwitchSqrt.weightKernel α₂ β₂ (k_u * (t : ℝ) + b_u)) *
                SwitchSqrt.eC ((((-A : ℤ) : ℝ) *
                  (((((k_mod : ℤ) * (t : ℤ) + b_mod : ℤ) : ZMod Q)⁻¹).val : ℝ)) / (Q : ℝ)) := by
          have hset_eq : S_e =
              ((Finset.Icc 1 N_hi).filter (fun d₁ : ℕ => Odd d₁ ∧ e ∣ d₁)).filter
                (fun d₁ : ℕ => IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q)) := by
            ext d₁; simp only [S_e, Finset.mem_filter]; tauto
          rw [hset_eq, odd_mult_Icc_eq_image_range he_pos he_odd]
          symm
          refine Finset.sum_bij (fun t _ => (2 * e) * t + e) ?_ ?_ ?_ ?_
          · intro t ht
            have ht_f := Finset.mem_filter.mp ht
            refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t, ht_f.1, rfl⟩, ?_⟩
            rw [hlin t, zmod_isUnit_iff_coprime_abs, Int.natAbs_neg, ← zmod_isUnit_iff_coprime_abs]
            exact ht_f.2
          · intro t₁ _ t₂ _ heq
            exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * e) (Nat.add_right_cancel heq)
          · intro d₁ hd₁
            have hd_f := Finset.mem_filter.mp hd₁
            obtain ⟨t, ht_r, rfl⟩ := Finset.mem_image.mp hd_f.1
            refine ⟨t, Finset.mem_filter.mpr ⟨ht_r, ?_⟩, rfl⟩
            have hu := hd_f.2
            rw [hlin t, zmod_isUnit_iff_coprime_abs, Int.natAbs_neg,
              ← zmod_isUnit_iff_coprime_abs] at hu
            exact hu
          · intro t ht
            have hu := (Finset.mem_filter.mp ht).2
            dsimp only [term_d1, k_u, b_u]
            have hu_arg : (((2 * e) * t + e : ℕ) : ℝ) / (D₁ : ℝ) =
                (((2 * e : ℕ) : ℝ) / (D₁ : ℝ)) * (t : ℝ) + (e : ℝ) / (D₁ : ℝ) := by
              push_cast; ring
            rw [hu_arg, hlin t, eC_zmodInvInt_neg hQ_pos A _ hu]
        rw [hbij]
        have hbd := @hwk2 Q L_t k_mod ⟨by omega⟩ hQ_sq b_mod (-A) α₁ β₁ α₂ β₂ k_u b_u hLt_Q
        rw [Int.natAbs_neg] at hbd
        exact le_of_norm_sum_filter_le _ _ _ _ _ (hbd.trans_eq (by dsimp only [B_kl]; ring))
      · have hs_eq : s = (ns : ℤ) := by dsimp only [ns]; omega
        set b_mod : ℤ := (r₁ : ℤ) + ((ns * e : ℕ) : ℤ)
        have hlin : ∀ t : ℕ,
            (r₁ : ℤ) + s * (((2 * e) * t + e : ℕ) : ℤ) =
              ((k_mod : ℤ) * (t : ℤ) + b_mod : ℤ) := by
          intro t
          dsimp only [k_mod, b_mod]
          rw [hs_eq]; push_cast; ring
        have hbij :
            (∑ d₁ ∈ S_e, term_d1 d₁) =
            ∑ t ∈ (Finset.range L_t).filter
                (fun t : ℕ => IsUnit (((k_mod : ℤ) * (t : ℤ) + b_mod : ℤ) : ZMod Q)),
              SwitchSqrt.weightKernel α₁ β₁ (k_u * (t : ℝ) + b_u) *
                star (SwitchSqrt.weightKernel α₂ β₂ (k_u * (t : ℝ) + b_u)) *
                SwitchSqrt.eC (((A : ℝ) *
                  (((((k_mod : ℤ) * (t : ℤ) + b_mod : ℤ) : ZMod Q)⁻¹).val : ℝ)) / (Q : ℝ)) := by
          have hset_eq : S_e =
              ((Finset.Icc 1 N_hi).filter (fun d₁ : ℕ => Odd d₁ ∧ e ∣ d₁)).filter
                (fun d₁ : ℕ => IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q)) := by
            ext d₁; simp only [S_e, Finset.mem_filter]; tauto
          rw [hset_eq, odd_mult_Icc_eq_image_range he_pos he_odd]
          symm
          refine Finset.sum_bij (fun t _ => (2 * e) * t + e) ?_ ?_ ?_ ?_
          · intro t ht
            have ht_f := Finset.mem_filter.mp ht
            refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t, ht_f.1, rfl⟩, ?_⟩
            rw [hlin t]; exact ht_f.2
          · intro t₁ _ t₂ _ heq
            exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * e) (Nat.add_right_cancel heq)
          · intro d₁ hd₁
            have hd_f := Finset.mem_filter.mp hd₁
            obtain ⟨t, ht_r, rfl⟩ := Finset.mem_image.mp hd_f.1
            refine ⟨t, Finset.mem_filter.mpr ⟨ht_r, ?_⟩, rfl⟩
            have hu := hd_f.2
            rwa [hlin t] at hu
          · intro t _
            dsimp only [term_d1, k_u, b_u]
            have hu_arg : (((2 * e) * t + e : ℕ) : ℝ) / (D₁ : ℝ) =
                (((2 * e : ℕ) : ℝ) / (D₁ : ℝ)) * (t : ℝ) + (e : ℝ) / (D₁ : ℝ) := by
              push_cast; ring
            rw [hu_arg, hlin t, @zmodInvInt_eq Q _ ⟨by omega⟩]
        rw [hbij]
        have hbd := @hwk2 Q L_t k_mod ⟨by omega⟩ hQ_sq b_mod A α₁ β₁ α₂ β₂ k_u b_u hLt_Q
        exact le_of_norm_sum_filter_le _ _ _ _ _ (hbd.trans_eq (by dsimp only [B_kl]; ring))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
      exact hB_nn
  -- Expand Coprime d₁ M_cop by Möbius on Icc (D₁ / 2 + 1) D_hi:
  by_cases hle_hi : D₁ / 2 + 1 ≤ D_hi
  · let Base := (Finset.Icc (D₁ / 2 + 1) D_hi).filter
      (fun d₁ : ℕ => Odd d₁ ∧ IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q))
    have hexp_mob :
        (∑ d₁ ∈ (Finset.Icc (D₁ / 2 + 1) D_hi).filter
            (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ M_cop ∧
              IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q)), term_d1 d₁) =
        ∑ e ∈ M_cop.divisors, (ArithmeticFunction.moebius e : ℂ) *
          ∑ d₁ ∈ (Finset.Icc (D₁ / 2 + 1) D_hi).filter
              (fun d₁ : ℕ => Odd d₁ ∧ e ∣ d₁ ∧
                IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q)), term_d1 d₁ := by
      have h1 : (Finset.Icc (D₁ / 2 + 1) D_hi).filter
            (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ M_cop ∧
              IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q)) =
          Base.filter (fun d₁ : ℕ => Nat.Coprime d₁ M_cop) := by
        ext d₁; simp only [Base, Finset.mem_filter]; tauto
      rw [h1, Finset.sum_filter (s := Base)]
      have h2 : ∀ d₁ ∈ Base,
          (if Nat.Coprime d₁ M_cop then term_d1 d₁ else 0) =
          ∑ e ∈ M_cop.divisors,
            if e ∣ d₁ then (ArithmeticFunction.moebius e : ℂ) * term_d1 d₁ else 0 := by
        intro d₁ _
        have haux : ∀ (TD : ℂ),
            (if Nat.Coprime d₁ M_cop then TD else 0) =
            ∑ e ∈ M_cop.divisors,
              if e ∣ d₁ then (ArithmeticFunction.moebius e : ℂ) * TD else 0 := by
          intro TD
          have hm := congrArg (· * TD) (sum_moebius_divisors_gcd_eq (d := d₁) hMcop)
          rw [Finset.sum_mul] at hm
          calc (if Nat.Coprime d₁ M_cop then TD else 0)
              = (if Nat.Coprime d₁ M_cop then (1 : ℂ) else 0) * TD := by
                by_cases hc : Nat.Coprime d₁ M_cop
                · rw [ite_eq_left hc, ite_eq_left hc, one_mul]
                · rw [ite_eq_right hc, ite_eq_right hc, zero_mul]
            _ = ∑ e ∈ M_cop.divisors,
                  (if e ∣ d₁ then (ArithmeticFunction.moebius e : ℂ) else 0) * TD := hm.symm
            _ = ∑ e ∈ M_cop.divisors,
                  if e ∣ d₁ then (ArithmeticFunction.moebius e : ℂ) * TD else 0 := by
                apply Finset.sum_congr rfl; intro e _
                by_cases hed : e ∣ d₁
                · rw [ite_eq_left hed, ite_eq_left hed]
                · rw [ite_eq_right hed, ite_eq_right hed, zero_mul]
        exact haux (term_d1 d₁)
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e _
      rw [Finset.mul_sum, ← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext d₁; simp only [Base, Finset.mem_filter]; tauto
    change ‖∑ d₁ ∈ (Finset.Icc (D₁ / 2 + 1) D_hi).filter
        (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ M_cop ∧
          IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q)), term_d1 d₁‖ ≤ _
    rw [hexp_mob]
    have hper_e : ∀ e ∈ M_cop.divisors,
        ‖(ArithmeticFunction.moebius e : ℂ) *
          ∑ d₁ ∈ (Finset.Icc (D₁ / 2 + 1) D_hi).filter
              (fun d₁ : ℕ => Odd d₁ ∧ e ∣ d₁ ∧
                IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q)), term_d1 d₁‖ ≤
        2 * B_kl := by
      intro e _
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_le_one e)).trans ?_
      let P_e (d₁ : ℕ) : Prop :=
        Odd d₁ ∧ e ∣ d₁ ∧ IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q)
      have hsub : (Finset.Icc 1 (D₁ / 2)).filter P_e ⊆ (Finset.Icc 1 D_hi).filter P_e := by
        intro d₁ hd₁
        have hf := Finset.mem_filter.mp hd₁
        have hI := Finset.mem_Icc.mp hf.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hI.1, by omega⟩, hf.2⟩
      have hsdiff : (Finset.Icc (D₁ / 2 + 1) D_hi).filter P_e =
          ((Finset.Icc 1 D_hi).filter P_e) \ ((Finset.Icc 1 (D₁ / 2)).filter P_e) := by
        ext d₁
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          exact ⟨⟨⟨by omega, h2⟩, hp⟩, fun ⟨⟨_, hle⟩, _⟩ => by omega⟩
        · rintro ⟨⟨⟨h1, h2⟩, hp⟩, hnot⟩
          refine ⟨⟨?_, h2⟩, hp⟩
          by_contra hlt
          exact hnot ⟨⟨h1, by omega⟩, hp⟩
      have hsum_sub :
          (∑ d₁ ∈ (Finset.Icc (D₁ / 2 + 1) D_hi).filter P_e, term_d1 d₁) =
          (∑ d₁ ∈ (Finset.Icc 1 D_hi).filter P_e, term_d1 d₁) -
          (∑ d₁ ∈ (Finset.Icc 1 (D₁ / 2)).filter P_e, term_d1 d₁) := by
        rw [hsdiff, Finset.sum_sdiff_eq_sub hsub]
      change ‖∑ d₁ ∈ (Finset.Icc (D₁ / 2 + 1) D_hi).filter P_e, term_d1 d₁‖ ≤ 2 * B_kl
      rw [hsum_sub]
      calc ‖(∑ d₁ ∈ (Finset.Icc 1 D_hi).filter P_e, term_d1 d₁) -
              (∑ d₁ ∈ (Finset.Icc 1 (D₁ / 2)).filter P_e, term_d1 d₁)‖
          ≤ ‖∑ d₁ ∈ (Finset.Icc 1 D_hi).filter P_e, term_d1 d₁‖ +
              ‖∑ d₁ ∈ (Finset.Icc 1 (D₁ / 2)).filter P_e, term_d1 d₁‖ := norm_sub_le _ _
        _ ≤ B_kl + B_kl := add_le_add (hprefix D_hi e hDhi) (hprefix (D₁ / 2) e (by omega))
        _ = 2 * B_kl := by ring
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper_e).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    dsimp only [B_kl]; ring_nf; exact le_rfl
  · have hemp : (Finset.Icc (D₁ / 2 + 1) D_hi).filter
        (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ M_cop ∧
          IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q)) = ∅ := by
      ext d₁
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      intro ⟨⟨h1, h2⟩, _⟩; omega
    change ‖∑ d₁ ∈ (Finset.Icc (D₁ / 2 + 1) D_hi).filter
        (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ M_cop ∧
          IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q)), term_d1 d₁‖ ≤ _
    rw [hemp, Finset.sum_empty, norm_zero]
    have : 0 ≤ (M_cop.divisors.card : ℝ) * (2 * B_kl) := by positivity
    refine this.trans_eq ?_
    dsimp only [B_kl]; ring

/-! ### Part 2: Off-Diagonal LCM Phase Combination & Factored GCD Bound -/

lemma gcd_mul_le_mul_gcd {x y m : ℕ} (hm : 1 ≤ m) :
    Nat.gcd (x * y) m ≤ Nat.gcd x m * Nat.gcd y m := by
  have hpos : 1 ≤ Nat.gcd x m * Nat.gcd y m :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_right x hm) (Nat.gcd_pos_of_pos_right y hm)
  refine Nat.le_of_dvd hpos ?_
  rw [← Nat.gcd_mul_right]
  refine Nat.dvd_gcd ?_ ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right m _))
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left m x))

lemma offdiag_lcm_props {d₃a d₃b B r₁ : ℕ}
    (ha_pos : 1 ≤ d₃a) (hb_pos : 1 ≤ d₃b) (ha_le : d₃a ≤ B) (hb_le : d₃b ≤ B)
    (ha_sq : Squarefree d₃a) (hb_sq : Squarefree d₃b)
    (hr₁ : r₁.Prime) (hB_r1 : B < r₁) :
    let M₃ := Nat.lcm d₃a d₃b
    1 ≤ M₃ ∧ M₃ ≤ B ^ 2 ∧ Squarefree M₃ ∧ Nat.Coprime M₃ r₁ := by
  intro M₃
  set e₃ := Nat.gcd d₃a d₃b
  have he3_pos : 1 ≤ e₃ := Nat.gcd_pos_of_pos_left d₃b ha_pos
  set vb := d₃b / e₃
  have hvb_eq : e₃ * vb = d₃b := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₃a d₃b)
  have hvb_dvd : vb ∣ d₃b := ⟨e₃, hvb_eq.symm.trans (mul_comm _ _)⟩
  have hvb_pos : 1 ≤ vb := Nat.pos_of_dvd_of_pos hvb_dvd hb_pos
  have hvb_sq : Squarefree vb := hb_sq.squarefree_of_dvd hvb_dvd
  have hM3_eq : M₃ = d₃a * vb := by
    dsimp only [M₃, vb, e₃]
    rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right d₃a d₃b)]
  have hcop_avb : Nat.Coprime d₃a vb := by
    refine Nat.coprime_of_dvd fun p hp hpa hpvb => ?_
    have hpb : p ∣ d₃b := hpvb.trans hvb_dvd
    have hpe : p ∣ e₃ := Nat.dvd_gcd hpa hpb
    have hp2 : p * p ∣ d₃b := by
      rw [← hvb_eq]; exact mul_dvd_mul hpe hpvb
    exact hp.ne_one (Nat.isUnit_iff.mp (hb_sq p hp2))
  have hM3_pos : 1 ≤ M₃ := by rw [hM3_eq]; exact Nat.mul_pos ha_pos hvb_pos
  have hM3_le : M₃ ≤ B ^ 2 := by
    rw [hM3_eq, sq]
    exact Nat.mul_le_mul ha_le ((Nat.le_of_dvd hb_pos hvb_dvd).trans hb_le)
  have hM3_sq : Squarefree M₃ := by
    rw [hM3_eq]
    exact Nat.squarefree_mul_iff.mpr ⟨hcop_avb, ha_sq, hvb_sq⟩
  have ha_r1 : Nat.Coprime d₃a r₁ :=
    (hr₁.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha_pos (by omega))).symm
  have hvb_r1 : Nat.Coprime vb r₁ :=
    (hr₁.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hvb_pos
        (lt_of_le_of_lt ((Nat.le_of_dvd hb_pos hvb_dvd).trans hb_le) hB_r1))).symm
  have hM3_r1 : Nat.Coprime M₃ r₁ := by rw [hM3_eq]; exact ha_r1.mul_left hvb_r1
  exact ⟨hM3_pos, hM3_le, hM3_sq, hM3_r1⟩

lemma pair_kloosterman_lcm_phase_eq
    {d₃a d₃b r₁ : ℕ} (ha_pos : 1 ≤ d₃a) (hb_pos : 1 ≤ d₃b) (hr₁_pos : 1 ≤ r₁)
    (C_a C_b x : ℤ) :
    let Q_a := d₃a * r₁
    let Q_b := d₃b * r₁
    let M₃ := Nat.lcm d₃a d₃b
    let u_a := M₃ / d₃a
    let u_b := M₃ / d₃b
    let Q := M₃ * r₁
    let A_ab : ℤ := (u_a : ℤ) * C_a - (u_b : ℤ) * C_b
    (if IsUnit (x : ZMod Q_a) then
        SwitchSqrt.eC (((C_a : ℝ) * (zmodInvInt Q_a x : ℝ)) / (Q_a : ℝ))
      else 0) *
    star (if IsUnit (x : ZMod Q_b) then
        SwitchSqrt.eC (((C_b : ℝ) * (zmodInvInt Q_b x : ℝ)) / (Q_b : ℝ))
      else 0) =
    if IsUnit (x : ZMod Q) then
      SwitchSqrt.eC (((A_ab : ℝ) * (zmodInvInt Q x : ℝ)) / (Q : ℝ))
    else 0 := by
  intro Q_a Q_b M₃ u_a u_b Q A_ab
  have hQa_pos : 1 ≤ Q_a := Nat.mul_pos ha_pos hr₁_pos
  have hQb_pos : 1 ≤ Q_b := Nat.mul_pos hb_pos hr₁_pos
  have hua_eq : d₃a * u_a = M₃ := Nat.mul_div_cancel' (Nat.dvd_lcm_left d₃a d₃b)
  have hub_eq : d₃b * u_b = M₃ := Nat.mul_div_cancel' (Nat.dvd_lcm_right d₃a d₃b)
  have hM3_pos : 1 ≤ M₃ := by
    have : M₃ ≠ 0 := Nat.lcm_ne_zero (by omega) (by omega)
    omega
  have hQ_pos : 1 ≤ Q := Nat.mul_pos hM3_pos hr₁_pos
  let _ : NeZero Q_a := ⟨by omega⟩
  let _ : NeZero Q_b := ⟨by omega⟩
  let _ : NeZero Q := ⟨by omega⟩
  have hQa_dvd_Q : Q_a ∣ Q := ⟨u_a, by dsimp [Q, Q_a]; rw [← hua_eq]; ring⟩
  have hQb_dvd_Q : Q_b ∣ Q := ⟨u_b, by dsimp [Q, Q_b]; rw [← hub_eq]; ring⟩
  have hunit_iff : (IsUnit (x : ZMod Q_a) ∧ IsUnit (x : ZMod Q_b)) ↔ IsUnit (x : ZMod Q) := by
    rw [zmod_isUnit_iff_coprime_abs, zmod_isUnit_iff_coprime_abs, zmod_isUnit_iff_coprime_abs]
    constructor
    · rintro ⟨h1, h2⟩
      have hd3b : Nat.Coprime x.natAbs d₃b :=
        Nat.Coprime.coprime_dvd_right (dvd_mul_right d₃b r₁) h2
      have hprod : Nat.Coprime x.natAbs (Q_a * d₃b) := h1.mul_right hd3b
      have hM_dvd : M₃ ∣ d₃a * d₃b := Nat.lcm_dvd (dvd_mul_right d₃a d₃b) (dvd_mul_left d₃b d₃a)
      have hQ_dvd : Q ∣ Q_a * d₃b := by
        obtain ⟨k, hk⟩ := hM_dvd
        exact ⟨k, by dsimp [Q, Q_a]; calc Q_a * d₃b = (d₃a * d₃b) * r₁ := by ring
          _ = (M₃ * k) * r₁ := by rw [hk]
          _ = M₃ * r₁ * k := by ring⟩
      exact Nat.Coprime.coprime_dvd_right hQ_dvd hprod
    · intro hQ_cop
      exact ⟨Nat.Coprime.coprime_dvd_right hQa_dvd_Q hQ_cop,
             Nat.Coprime.coprime_dvd_right hQb_dvd_Q hQ_cop⟩
  by_cases huQ : IsUnit (x : ZMod Q)
  · obtain ⟨hua, hub⟩ := hunit_iff.mpr huQ
    rw [ite_eq_left hua, ite_eq_left hub, ite_eq_left huQ]
    rw [zmodInvInt_eq Q_a x, zmodInvInt_eq Q_b x, zmodInvInt_eq Q x]
    set invQ : ℕ := ((x : ZMod Q)⁻¹).val
    set invA : ℕ := ((x : ZMod Q_a)⁻¹).val
    set invB : ℕ := ((x : ZMod Q_b)⁻¹).val
    have hxuQ : (x : ZMod Q) * (invQ : ZMod Q) = 1 := by
      rw [ZMod.natCast_zmod_val]; exact ZMod.mul_inv_of_unit _ huQ
    have hdvd_a : (Q_a : ℤ) ∣ ((invA : ℤ) - (invQ : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have h1 : (x : ZMod Q_a) * (invA : ZMod Q_a) = 1 := by
        rw [ZMod.natCast_zmod_val]; exact ZMod.mul_inv_of_unit _ hua
      have h2 : (x : ZMod Q_a) * (invQ : ZMod Q_a) = 1 := by
        have hc := congrArg (ZMod.castHom hQa_dvd_Q (ZMod Q_a)) hxuQ
        rwa [map_mul, map_one, map_intCast, map_natCast] at hc
      rw [hua.mul_left_cancel (h1.trans h2.symm), sub_self]
    have hdvd_b : (Q_b : ℤ) ∣ ((invB : ℤ) - (invQ : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have h1 : (x : ZMod Q_b) * (invB : ZMod Q_b) = 1 := by
        rw [ZMod.natCast_zmod_val]; exact ZMod.mul_inv_of_unit _ hub
      have h2 : (x : ZMod Q_b) * (invQ : ZMod Q_b) = 1 := by
        have hc := congrArg (ZMod.castHom hQb_dvd_Q (ZMod Q_b)) hxuQ
        rwa [map_mul, map_one, map_intCast, map_natCast] at hc
      rw [hub.mul_left_cancel (h1.trans h2.symm), sub_self]
    obtain ⟨za, hza⟩ := hdvd_a
    obtain ⟨zb, hzb⟩ := hdvd_b
    have hstar_b :
        star (SwitchSqrt.eC (((C_b : ℝ) * (invB : ℝ)) / (Q_b : ℝ))) =
        SwitchSqrt.eC (((-C_b : ℝ) * (invB : ℝ)) / (Q_b : ℝ)) := by
      change (starRingEnd ℂ) _ = _
      rw [SwitchSqrt.star_eC]
      congr 1; ring
    rw [hstar_b, ← SwitchSqrt.eC_add]
    apply SwitchSqrt.eC_eq_of_int_sub (k := C_a * za - C_b * zb)
    have hQaR : (Q_a : ℝ) ≠ 0 := by exact_mod_cast (show Q_a ≠ 0 by omega)
    have hQbR : (Q_b : ℝ) ≠ 0 := by exact_mod_cast (show Q_b ≠ 0 by omega)
    have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
    have hQ_ua : (Q : ℝ) = (u_a : ℝ) * (Q_a : ℝ) := by
      have : Q = u_a * Q_a := by dsimp [Q, Q_a]; rw [← hua_eq]; ring
      exact_mod_cast this
    have hQ_ub : (Q : ℝ) = (u_b : ℝ) * (Q_b : ℝ) := by
      have : Q = u_b * Q_b := by dsimp [Q, Q_b]; rw [← hub_eq]; ring
      exact_mod_cast this
    have huaR : (u_a : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hQ_ua; exact hQR hQ_ua
    have hubR : (u_b : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hQ_ub; exact hQR hQ_ub
    have hzaR : (invA : ℝ) - (invQ : ℝ) = (Q_a : ℝ) * (za : ℝ) := by exact_mod_cast hza
    have hzbR : (invB : ℝ) - (invQ : ℝ) = (Q_b : ℝ) * (zb : ℝ) := by exact_mod_cast hzb
    have huza : (u_a : ℝ) * ((invA : ℝ) - (invQ : ℝ)) = (Q : ℝ) * (za : ℝ) := by
      rw [hzaR, hQ_ua]; ring
    have huzb : (u_b : ℝ) * ((invB : ℝ) - (invQ : ℝ)) = (Q : ℝ) * (zb : ℝ) := by
      rw [hzbR, hQ_ub]; ring
    have hAabR : (A_ab : ℝ) = (u_a : ℝ) * (C_a : ℝ) - (u_b : ℝ) * (C_b : ℝ) := by
      dsimp [A_ab]; push_cast; ring
    rw [hAabR]
    have hfrac1 : ((C_a : ℝ) * (invA : ℝ)) / (Q_a : ℝ) =
        ((u_a : ℝ) * (C_a : ℝ) * (invA : ℝ)) / (Q : ℝ) := by
      rw [hQ_ua]; field_simp [hQaR, huaR]
    have hfrac2 : ((-C_b : ℝ) * (invB : ℝ)) / (Q_b : ℝ) =
        (-(u_b : ℝ) * (C_b : ℝ) * (invB : ℝ)) / (Q : ℝ) := by
      rw [hQ_ub]; field_simp [hQbR, hubR]
    rw [hfrac1, hfrac2]
    push_cast
    field_simp [hQR]
    linear_combination (C_a : ℝ) * huza - (C_b : ℝ) * huzb
  · rw [ite_eq_right huQ]
    have hnot : ¬ (IsUnit (x : ZMod Q_a) ∧ IsUnit (x : ZMod Q_b)) := fun h => huQ (hunit_iff.mp h)
    by_cases hua : IsUnit (x : ZMod Q_a)
    · have hub : ¬ IsUnit (x : ZMod Q_b) := fun hb => hnot ⟨hua, hb⟩
      rw [ite_eq_right hub, star_zero, mul_zero]
    · rw [ite_eq_right hua, zero_mul]

/-- Prime-free zero-phase criterion modulo `r₁` and squarefree factored GCD bound on `M₃ * r₁`
for nonzero-phase off-diagonal tuple pairs. -/
lemma offdiag_r1_coprime_and_factored_gcd
    {N B r₁ d₂a d₃a d₂b d₃b : ℕ} {s h_a h_b : ℤ}
    (ha2_pos : 1 ≤ d₂a) (ha3_pos : 1 ≤ d₃a) (hb2_pos : 1 ≤ d₂b) (hb3_pos : 1 ≤ d₃b)
    (ha2_le : d₂a ≤ B) (ha3_le : d₃a ≤ B) (hb2_le : d₂b ≤ B) (hb3_le : d₃b ≤ B)
    (ha3_sq : Squarefree d₃a) (hb3_sq : Squarefree d₃b)
    (ha3_N : Nat.Coprime d₃a N) (hb3_N : Nat.Coprime d₃b N)
    (hr₁ : r₁.Prime) (hB_r1 : B < r₁) (hr₁_N : ¬ r₁ ∣ N)
    (hs_ne : s ≠ 0) (hs_lt : s.natAbs < r₁)
    (hga_s : (Nat.gcd d₂a d₃a : ℤ) ∣ s) (hgb_s : (Nat.gcd d₂b d₃b : ℤ) ∣ s)
    (hdiff_ne : h_b * ((Nat.gcd d₂a d₃a * (d₂a / Nat.gcd d₂a d₃a) * (d₃a / Nat.gcd d₂a d₃a) : ℕ) : ℤ) ≠
      h_a * ((Nat.gcd d₂b d₃b * (d₂b / Nat.gcd d₂b d₃b) * (d₃b / Nat.gcd d₂b d₃b) : ℕ) : ℤ))
    (hdiff_lt : (h_b * ((Nat.gcd d₂a d₃a * (d₂a / Nat.gcd d₂a d₃a) * (d₃a / Nat.gcd d₂a d₃a) : ℕ) : ℤ) -
      h_a * ((Nat.gcd d₂b d₃b * (d₂b / Nat.gcd d₂b d₃b) * (d₃b / Nat.gcd d₂b d₃b) : ℕ) : ℤ)).natAbs < r₁) :
    let ga := Nat.gcd d₂a d₃a
    let d₂ap := d₂a / ga
    let d₃ap := d₃a / ga
    let gb := Nat.gcd d₂b d₃b
    let d₂bp := d₂b / gb
    let d₃bp := d₃b / gb
    let Q_a := d₃ap * r₁
    let Q_b := d₃bp * r₁
    let M₃ := Nat.lcm d₃ap d₃bp
    let u_a := M₃ / d₃ap
    let u_b := M₃ / d₃bp
    let Q := M₃ * r₁
    let C_a : ℤ := - h_a * (N : ℤ) * (s / (ga : ℤ)) * (zmodInvNat Q_a d₂ap : ℤ)
    let C_b : ℤ := - h_b * (N : ℤ) * (s / (gb : ℤ)) * (zmodInvNat Q_b d₂bp : ℤ)
    let A_ab : ℤ := (u_a : ℤ) * C_a - (u_b : ℤ) * C_b
    Nat.gcd A_ab.natAbs Q * Q ≤
      (d₃ap * Nat.gcd h_a.natAbs d₃ap * Nat.gcd s.natAbs d₃ap) *
      (d₃bp * Nat.gcd h_b.natAbs d₃bp * Nat.gcd s.natAbs d₃bp) * r₁ := by
  intro ga d₂ap d₃ap gb d₂bp d₃bp Q_a Q_b M₃ u_a u_b Q C_a C_b A_ab
  have hga_pos : 1 ≤ ga := Nat.gcd_pos_of_pos_left d₃a ha2_pos
  have hgb_pos : 1 ≤ gb := Nat.gcd_pos_of_pos_left d₃b hb2_pos
  have hd2ap_pos : 1 ≤ d₂ap := Nat.div_pos (Nat.le_of_dvd ha2_pos (Nat.gcd_dvd_left _ _)) hga_pos
  have hd3ap_pos : 1 ≤ d₃ap := Nat.div_pos (Nat.le_of_dvd ha3_pos (Nat.gcd_dvd_right _ _)) hga_pos
  have hd2bp_pos : 1 ≤ d₂bp := Nat.div_pos (Nat.le_of_dvd hb2_pos (Nat.gcd_dvd_left _ _)) hgb_pos
  have hd3bp_pos : 1 ≤ d₃bp := Nat.div_pos (Nat.le_of_dvd hb3_pos (Nat.gcd_dvd_right _ _)) hgb_pos
  have hd2ap_le : d₂ap ≤ B := (Nat.div_le_self _ _).trans ha2_le
  have hd3ap_le : d₃ap ≤ B := (Nat.div_le_self _ _).trans ha3_le
  have hd2bp_le : d₂bp ≤ B := (Nat.div_le_self _ _).trans hb2_le
  have hd3bp_le : d₃bp ≤ B := (Nat.div_le_self _ _).trans hb3_le
  have hd3ap_dvd : d₃ap ∣ d₃a :=
    ⟨ga, (Nat.mul_div_cancel' (Nat.gcd_dvd_right d₂a d₃a)).symm.trans (mul_comm _ _)⟩
  have hd3bp_dvd : d₃bp ∣ d₃b :=
    ⟨gb, (Nat.mul_div_cancel' (Nat.gcd_dvd_right d₂b d₃b)).symm.trans (mul_comm _ _)⟩
  have hd3ap_sq : Squarefree d₃ap := ha3_sq.squarefree_of_dvd hd3ap_dvd
  have hd3bp_sq : Squarefree d₃bp := hb3_sq.squarefree_of_dvd hd3bp_dvd
  obtain ⟨hM3_pos, _, _, hM3_r1⟩ := offdiag_lcm_props hd3ap_pos hd3bp_pos hd3ap_le hd3bp_le
    hd3ap_sq hd3bp_sq hr₁ hB_r1
  have hcop_23a : Nat.Coprime d₂ap d₃ap := Nat.coprime_div_gcd_div_gcd hga_pos
  have hcop_23b : Nat.Coprime d₂bp d₃bp := Nat.coprime_div_gcd_div_gcd hgb_pos
  have hcop_2a_r1 : Nat.Coprime d₂ap r₁ :=
    (hr₁.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd2ap_pos (by omega))).symm
  have hcop_2b_r1 : Nat.Coprime d₂bp r₁ :=
    (hr₁.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd2bp_pos (by omega))).symm
  have hcop_2a_Qa : Nat.Coprime d₂ap Q_a := hcop_23a.mul_right hcop_2a_r1
  have hcop_2b_Qb : Nat.Coprime d₂bp Q_b := hcop_23b.mul_right hcop_2b_r1
  have hQa_pos : 1 ≤ Q_a := Nat.mul_pos hd3ap_pos hr₁.pos
  have hQb_pos : 1 ≤ Q_b := Nat.mul_pos hd3bp_pos hr₁.pos
  let _ : NeZero r₁ := ⟨hr₁.ne_zero⟩
  let _ : NeZero Q_a := ⟨by omega⟩
  let _ : NeZero Q_b := ⟨by omega⟩
  set mLa := ga * d₂ap * d₃ap
  set mLb := gb * d₂bp * d₃bp
  have hua_eq : d₃ap * u_a = M₃ := Nat.mul_div_cancel' (Nat.dvd_lcm_left d₃ap d₃bp)
  have hub_eq : d₃bp * u_b = M₃ := Nat.mul_div_cancel' (Nat.dvd_lcm_right d₃ap d₃bp)
  have hAab_cop_r1 : Nat.Coprime A_ab.natAbs r₁ := by
    refine (hr₁.coprime_iff_not_dvd.mpr fun hdvd_r1 => ?_).symm
    have hdvdZ : (r₁ : ℤ) ∣ A_ab := Int.ofNat_dvd_left.mpr hdvd_r1
    have hz0 : (A_ab : ZMod r₁) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd A_ab r₁).mpr hdvdZ
    have hinv_a_r1 : (d₂ap : ZMod r₁) * (zmodInvNat Q_a d₂ap : ZMod r₁) = 1 := by
      have h1 : (d₂ap : ZMod Q_a) * (zmodInvNat Q_a d₂ap : ZMod Q_a) = 1 := by
        rw [zmodInvNat_eq, ZMod.natCast_zmod_val]
        exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime d₂ap Q_a).mpr hcop_2a_Qa)
      have hc := congrArg (ZMod.castHom (dvd_mul_left r₁ d₃ap) (ZMod r₁)) h1
      rwa [map_mul, map_one, map_natCast, map_natCast] at hc
    have hinv_b_r1 : (d₂bp : ZMod r₁) * (zmodInvNat Q_b d₂bp : ZMod r₁) = 1 := by
      have h1 : (d₂bp : ZMod Q_b) * (zmodInvNat Q_b d₂bp : ZMod Q_b) = 1 := by
        rw [zmodInvNat_eq, ZMod.natCast_zmod_val]
        exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime d₂bp Q_b).mpr hcop_2b_Qb)
      have hc := congrArg (ZMod.castHom (dvd_mul_left r₁ d₃bp) (ZMod r₁)) h1
      rwa [map_mul, map_one, map_natCast, map_natCast] at hc
    have hgs_a : (ga : ZMod r₁) * (((s / (ga : ℤ) : ℤ)) : ZMod r₁) = (s : ZMod r₁) := by
      have heq := Int.mul_ediv_cancel' hga_s
      have hcast := congrArg (fun z : ℤ => (z : ZMod r₁)) heq
      simpa using hcast
    have hgs_b : (gb : ZMod r₁) * (((s / (gb : ℤ) : ℤ)) : ZMod r₁) = (s : ZMod r₁) := by
      have heq := Int.mul_ediv_cancel' hgb_s
      have hcast := congrArg (fun z : ℤ => (z : ZMod r₁)) heq
      simpa using hcast
    have hua_z : (d₃ap : ZMod r₁) * (u_a : ZMod r₁) = (M₃ : ZMod r₁) := by
      rw [← Nat.cast_mul, hua_eq]
    have hub_z : (d₃bp : ZMod r₁) * (u_b : ZMod r₁) = (M₃ : ZMod r₁) := by
      rw [← Nat.cast_mul, hub_eq]
    have hterm_a : (mLa : ZMod r₁) * (((u_a : ℤ) * C_a : ℤ) : ZMod r₁) =
        -(h_a : ZMod r₁) * (N : ZMod r₁) * (s : ZMod r₁) * (M₃ : ZMod r₁) := by
      dsimp only [mLa, C_a]
      push_cast
      calc ((ga : ZMod r₁) * (d₂ap : ZMod r₁) * (d₃ap : ZMod r₁)) *
              ((u_a : ZMod r₁) * (-(h_a : ZMod r₁) * (N : ZMod r₁) *
                (((s / (ga : ℤ) : ℤ)) : ZMod r₁) * (zmodInvNat Q_a d₂ap : ZMod r₁)))
          = -(h_a : ZMod r₁) * (N : ZMod r₁) *
              ((ga : ZMod r₁) * (((s / (ga : ℤ) : ℤ)) : ZMod r₁)) *
              ((d₂ap : ZMod r₁) * (zmodInvNat Q_a d₂ap : ZMod r₁)) *
              ((d₃ap : ZMod r₁) * (u_a : ZMod r₁)) := by ring
        _ = -(h_a : ZMod r₁) * (N : ZMod r₁) * (s : ZMod r₁) * (M₃ : ZMod r₁) := by
            rw [hgs_a, hinv_a_r1, hua_z]; ring
    have hterm_b : (mLb : ZMod r₁) * (((u_b : ℤ) * C_b : ℤ) : ZMod r₁) =
        -(h_b : ZMod r₁) * (N : ZMod r₁) * (s : ZMod r₁) * (M₃ : ZMod r₁) := by
      dsimp only [mLb, C_b]
      push_cast
      calc ((gb : ZMod r₁) * (d₂bp : ZMod r₁) * (d₃bp : ZMod r₁)) *
              ((u_b : ZMod r₁) * (-(h_b : ZMod r₁) * (N : ZMod r₁) *
                (((s / (gb : ℤ) : ℤ)) : ZMod r₁) * (zmodInvNat Q_b d₂bp : ZMod r₁)))
          = -(h_b : ZMod r₁) * (N : ZMod r₁) *
              ((gb : ZMod r₁) * (((s / (gb : ℤ) : ℤ)) : ZMod r₁)) *
              ((d₂bp : ZMod r₁) * (zmodInvNat Q_b d₂bp : ZMod r₁)) *
              ((d₃bp : ZMod r₁) * (u_b : ZMod r₁)) := by ring
        _ = -(h_b : ZMod r₁) * (N : ZMod r₁) * (s : ZMod r₁) * (M₃ : ZMod r₁) := by
            rw [hgs_b, hinv_b_r1, hub_z]; ring
    have hcomb : (mLa : ZMod r₁) * (mLb : ZMod r₁) * (A_ab : ZMod r₁) =
        (N : ZMod r₁) * (s : ZMod r₁) * (M₃ : ZMod r₁) *
          (((h_b * (mLa : ℤ) - h_a * (mLb : ℤ)) : ℤ) : ZMod r₁) := by
      have hA : (A_ab : ZMod r₁) =
          (((u_a : ℤ) * C_a : ℤ) : ZMod r₁) - (((u_b : ℤ) * C_b : ℤ) : ZMod r₁) := by
        dsimp only [A_ab]; push_cast; rfl
      rw [hA, mul_sub]
      have h1 : (mLa : ZMod r₁) * (mLb : ZMod r₁) * (((u_a : ℤ) * C_a : ℤ) : ZMod r₁) =
          (mLb : ZMod r₁) * ((mLa : ZMod r₁) * (((u_a : ℤ) * C_a : ℤ) : ZMod r₁)) := by ring
      have h2 : (mLa : ZMod r₁) * (mLb : ZMod r₁) * (((u_b : ℤ) * C_b : ℤ) : ZMod r₁) =
          (mLa : ZMod r₁) * ((mLb : ZMod r₁) * (((u_b : ℤ) * C_b : ℤ) : ZMod r₁)) := by ring
      rw [h1, h2, hterm_a, hterm_b]
      push_cast; ring
    rw [hz0, mul_zero] at hcomb
    have huN : IsUnit (N : ZMod r₁) :=
      (ZMod.isUnit_iff_coprime N r₁).mpr (hr₁.coprime_iff_not_dvd.mpr hr₁_N).symm
    have hus : IsUnit (s : ZMod r₁) :=
      (zmod_isUnit_iff_coprime_abs s r₁).mpr
        (hr₁.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hs_ne) hs_lt)).symm
    have huM : IsUnit (M₃ : ZMod r₁) := (ZMod.isUnit_iff_coprime M₃ r₁).mpr hM3_r1
    have hdiff_z : (((h_b * (mLa : ℤ) - h_a * (mLb : ℤ)) : ℤ) : ZMod r₁) = 0 :=
      ((huN.mul hus).mul huM).mul_left_cancel (hcomb.symm.trans (mul_zero _).symm)
    have hdvd_diff : r₁ ∣ (h_b * (mLa : ℤ) - h_a * (mLb : ℤ)).natAbs :=
      Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ r₁).mp hdiff_z)
    have hpos_diff : 0 < (h_b * (mLa : ℤ) - h_a * (mLb : ℤ)).natAbs :=
      Int.natAbs_pos.mpr (sub_ne_zero.mpr hdiff_ne)
    exact Nat.not_dvd_of_pos_of_lt hpos_diff hdiff_lt hdvd_diff
  have hgcd_Q_M3 : Nat.gcd A_ab.natAbs Q = Nat.gcd A_ab.natAbs M₃ := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      have hd : Nat.gcd A_ab.natAbs Q ∣ M₃ * r₁ := Nat.gcd_dvd_right _ _
      have hcop : Nat.Coprime (Nat.gcd A_ab.natAbs Q) r₁ :=
        Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) hAab_cop_r1
      exact hcop.dvd_of_dvd_mul_right hd
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right M₃ r₁))
  set e₃ := Nat.gcd d₃ap d₃bp
  have he3_pos : 1 ≤ e₃ := Nat.gcd_pos_of_pos_left d₃bp hd3ap_pos
  set va := d₃ap / e₃
  set vb := d₃bp / e₃
  have hva_eq : e₃ * va = d₃ap := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₃ap d₃bp)
  have hvb_eq : e₃ * vb = d₃bp := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₃ap d₃bp)
  have hva_dvd : va ∣ d₃ap := ⟨e₃, hva_eq.symm.trans (mul_comm _ _)⟩
  have hvb_dvd : vb ∣ d₃bp := ⟨e₃, hvb_eq.symm.trans (mul_comm _ _)⟩
  have hcop_vab : Nat.Coprime va vb := Nat.coprime_div_gcd_div_gcd he3_pos
  have hcop_eva : Nat.Coprime e₃ va := (Nat.squarefree_mul_iff.mp (hva_eq ▸ hd3ap_sq)).1
  have hcop_evb : Nat.Coprime e₃ vb := (Nat.squarefree_mul_iff.mp (hvb_eq ▸ hd3bp_sq)).1
  have hM3_ev : M₃ = e₃ * va * vb := by
    have h1 : M₃ = d₃ap * vb := by
      dsimp only [M₃, vb, e₃]
      rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right d₃ap d₃bp)]
    rw [h1, ← hva_eq]
  have hua_vb : u_a = vb := by
    apply Nat.eq_of_mul_eq_mul_left hd3ap_pos
    rw [hua_eq, hM3_ev, hva_eq]
  have hub_va : u_b = va := by
    apply Nat.eq_of_mul_eq_mul_left hd3bp_pos
    rw [hub_eq, hM3_ev, ← hvb_eq]
    ring
  have hgcd_va : Nat.gcd A_ab.natAbs va ∣ Nat.gcd (h_a.natAbs * s.natAbs) d₃ap := by
    refine Nat.dvd_gcd ?_ ((Nat.gcd_dvd_right _ _).trans hva_dvd)
    have hd_va : Nat.gcd A_ab.natAbs va ∣ va := Nat.gcd_dvd_right _ _
    have hd_A : (Nat.gcd A_ab.natAbs va : ℤ) ∣ A_ab :=
      Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    have hd_ub : (Nat.gcd A_ab.natAbs va : ℤ) ∣ (u_b : ℤ) * C_b := by
      rw [hub_va]
      exact (Int.ofNat_dvd.mpr hd_va).trans ⟨C_b, rfl⟩
    have hd_ua : (Nat.gcd A_ab.natAbs va : ℤ) ∣ (u_a : ℤ) * C_a := by
      have : (u_a : ℤ) * C_a = A_ab + (u_b : ℤ) * C_b := by dsimp [A_ab]; ring
      rw [this]; exact dvd_add hd_A hd_ub
    have hd_ua_nat : Nat.gcd A_ab.natAbs va ∣
        u_a * N * zmodInvNat Q_a d₂ap * (h_a * (s / (ga : ℤ))).natAbs := by
      have h1 : ((u_a : ℤ) * C_a).natAbs =
          u_a * N * zmodInvNat Q_a d₂ap * (h_a * (s / (ga : ℤ))).natAbs := by
        dsimp only [C_a]
        have heq : (u_a : ℤ) * (-h_a * (N : ℤ) * (s / (ga : ℤ)) * (zmodInvNat Q_a d₂ap : ℤ)) =
            -((u_a * N * zmodInvNat Q_a d₂ap : ℕ) : ℤ) * (h_a * (s / (ga : ℤ))) := by
          push_cast; ring
        rw [heq, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
      rw [← h1]
      exact Int.ofNat_dvd_left.mp hd_ua
    have hcop_ua_va : Nat.Coprime u_a va := by rw [hua_vb]; exact hcop_vab.symm
    have hcop_N_va : Nat.Coprime N va :=
      (Nat.Coprime.coprime_dvd_left hva_dvd
        (Nat.Coprime.coprime_dvd_left hd3ap_dvd ha3_N)).symm
    have hcop_inv_va : Nat.Coprime (zmodInvNat Q_a d₂ap) va :=
      Nat.Coprime.coprime_dvd_right (hva_dvd.trans (dvd_mul_right d₃ap r₁))
        (zmodInvNat_coprime hQa_pos hcop_2a_Qa)
    have hcop_mult : Nat.Coprime (Nat.gcd A_ab.natAbs va) (u_a * N * zmodInvNat Q_a d₂ap) :=
      Nat.Coprime.coprime_dvd_left hd_va
        (((hcop_ua_va.mul_left hcop_N_va).mul_left hcop_inv_va).symm)
    have hd_hk : Nat.gcd A_ab.natAbs va ∣ (h_a * (s / (ga : ℤ))).natAbs :=
      hcop_mult.dvd_of_dvd_mul_left hd_ua_nat
    have hhk_dvd_hs : (h_a * (s / (ga : ℤ))).natAbs ∣ h_a.natAbs * s.natAbs := by
      rw [Int.natAbs_mul]
      refine mul_dvd_mul_left h_a.natAbs ?_
      exact ⟨ga, by
        have := congrArg Int.natAbs (Int.mul_ediv_cancel' hga_s).symm
        rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm] at this
        exact this⟩
    exact hd_hk.trans hhk_dvd_hs
  have hgcd_vb : Nat.gcd A_ab.natAbs vb ∣ Nat.gcd (h_b.natAbs * s.natAbs) d₃bp := by
    refine Nat.dvd_gcd ?_ ((Nat.gcd_dvd_right _ _).trans hvb_dvd)
    have hd_vb : Nat.gcd A_ab.natAbs vb ∣ vb := Nat.gcd_dvd_right _ _
    have hd_A : (Nat.gcd A_ab.natAbs vb : ℤ) ∣ A_ab :=
      Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    have hd_ua : (Nat.gcd A_ab.natAbs vb : ℤ) ∣ (u_a : ℤ) * C_a := by
      rw [hua_vb]
      exact (Int.ofNat_dvd.mpr hd_vb).trans ⟨C_a, rfl⟩
    have hd_ub : (Nat.gcd A_ab.natAbs vb : ℤ) ∣ (u_b : ℤ) * C_b := by
      have : (u_b : ℤ) * C_b = (u_a : ℤ) * C_a - A_ab := by dsimp [A_ab]; ring
      rw [this]; exact dvd_sub hd_ua hd_A
    have hd_ub_nat : Nat.gcd A_ab.natAbs vb ∣
        u_b * N * zmodInvNat Q_b d₂bp * (h_b * (s / (gb : ℤ))).natAbs := by
      have h1 : ((u_b : ℤ) * C_b).natAbs =
          u_b * N * zmodInvNat Q_b d₂bp * (h_b * (s / (gb : ℤ))).natAbs := by
        dsimp only [C_b]
        have heq : (u_b : ℤ) * (-h_b * (N : ℤ) * (s / (gb : ℤ)) * (zmodInvNat Q_b d₂bp : ℤ)) =
            -((u_b * N * zmodInvNat Q_b d₂bp : ℕ) : ℤ) * (h_b * (s / (gb : ℤ))) := by
          push_cast; ring
        rw [heq, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
      rw [← h1]
      exact Int.ofNat_dvd_left.mp hd_ub
    have hcop_ub_vb : Nat.Coprime u_b vb := by rw [hub_va]; exact hcop_vab
    have hcop_N_vb : Nat.Coprime N vb :=
      (Nat.Coprime.coprime_dvd_left hvb_dvd
        (Nat.Coprime.coprime_dvd_left hd3bp_dvd hb3_N)).symm
    have hcop_inv_vb : Nat.Coprime (zmodInvNat Q_b d₂bp) vb :=
      Nat.Coprime.coprime_dvd_right (hvb_dvd.trans (dvd_mul_right d₃bp r₁))
        (zmodInvNat_coprime hQb_pos hcop_2b_Qb)
    have hcop_mult : Nat.Coprime (Nat.gcd A_ab.natAbs vb) (u_b * N * zmodInvNat Q_b d₂bp) :=
      Nat.Coprime.coprime_dvd_left hd_vb
        (((hcop_ub_vb.mul_left hcop_N_vb).mul_left hcop_inv_vb).symm)
    have hd_hk : Nat.gcd A_ab.natAbs vb ∣ (h_b * (s / (gb : ℤ))).natAbs :=
      hcop_mult.dvd_of_dvd_mul_left hd_ub_nat
    have hhk_dvd_hs : (h_b * (s / (gb : ℤ))).natAbs ∣ h_b.natAbs * s.natAbs := by
      rw [Int.natAbs_mul]
      refine mul_dvd_mul_left h_b.natAbs ?_
      exact ⟨gb, by
        have := congrArg Int.natAbs (Int.mul_ediv_cancel' hgb_s).symm
        rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm] at this
        exact this⟩
    exact hd_hk.trans hhk_dvd_hs
  have hgcd_M3_dvd : Nat.gcd A_ab.natAbs M₃ ∣
      e₃ * Nat.gcd (h_a.natAbs * s.natAbs) d₃ap * Nat.gcd (h_b.natAbs * s.natAbs) d₃bp := by
    have hd_ev : Nat.gcd A_ab.natAbs M₃ ∣ e₃ * (va * vb) := by
      rw [← mul_assoc, ← hM3_ev]; exact Nat.gcd_dvd_right _ _
    set G := Nat.gcd A_ab.natAbs M₃
    have hG_A : G ∣ A_ab.natAbs := Nat.gcd_dvd_left _ _
    have hG_eq : G = Nat.gcd G e₃ * Nat.gcd G va * Nat.gcd G vb := by
      have h1 : Nat.Coprime e₃ (va * vb) := hcop_eva.mul_right hcop_evb
      have hG_M : G = Nat.gcd G (e₃ * (va * vb)) := (Nat.gcd_eq_left hd_ev).symm
      calc G = Nat.gcd G (e₃ * (va * vb)) := hG_M
        _ = Nat.gcd G e₃ * Nat.gcd G (va * vb) := h1.gcd_mul G
        _ = Nat.gcd G e₃ * (Nat.gcd G va * Nat.gcd G vb) := by rw [hcop_vab.gcd_mul G]
        _ = Nat.gcd G e₃ * Nat.gcd G va * Nat.gcd G vb := by rw [← mul_assoc]
    rw [hG_eq]
    refine mul_dvd_mul (mul_dvd_mul (Nat.gcd_dvd_right G e₃) ?_) ?_
    · exact (Nat.dvd_gcd ((Nat.gcd_dvd_left G va).trans hG_A) (Nat.gcd_dvd_right G va)).trans hgcd_va
    · exact (Nat.dvd_gcd ((Nat.gcd_dvd_left G vb).trans hG_A) (Nat.gcd_dvd_right G vb)).trans hgcd_vb
  have htarget_pos : 1 ≤ e₃ * Nat.gcd (h_a.natAbs * s.natAbs) d₃ap *
      Nat.gcd (h_b.natAbs * s.natAbs) d₃bp :=
    Nat.mul_pos (Nat.mul_pos he3_pos (Nat.gcd_pos_of_pos_right _ hd3ap_pos))
      (Nat.gcd_pos_of_pos_right _ hd3bp_pos)
  have hgcd_M3_le : Nat.gcd A_ab.natAbs M₃ ≤
      e₃ * (Nat.gcd h_a.natAbs d₃ap * Nat.gcd s.natAbs d₃ap) *
        (Nat.gcd h_b.natAbs d₃bp * Nat.gcd s.natAbs d₃bp) :=
    (Nat.le_of_dvd htarget_pos hgcd_M3_dvd).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left e₃ (gcd_mul_le_mul_gcd hd3ap_pos))
        (gcd_mul_le_mul_gcd hd3bp_pos))
  rw [hgcd_Q_M3]
  dsimp only [Q]
  calc Nat.gcd A_ab.natAbs M₃ * (M₃ * r₁)
      ≤ (e₃ * (Nat.gcd h_a.natAbs d₃ap * Nat.gcd s.natAbs d₃ap) *
          (Nat.gcd h_b.natAbs d₃bp * Nat.gcd s.natAbs d₃bp)) * ((e₃ * va * vb) * r₁) := by
        rw [← hM3_ev]
        exact Nat.mul_le_mul_right (M₃ * r₁) hgcd_M3_le
    _ = ((e₃ * va) * Nat.gcd h_a.natAbs d₃ap * Nat.gcd s.natAbs d₃ap) *
        ((e₃ * vb) * Nat.gcd h_b.natAbs d₃bp * Nat.gcd s.natAbs d₃bp) * r₁ := by ring
    _ = (d₃ap * Nat.gcd h_a.natAbs d₃ap * Nat.gcd s.natAbs d₃ap) *
        (d₃bp * Nat.gcd h_b.natAbs d₃bp * Nat.gcd s.natAbs d₃bp) * r₁ := by
        rw [hva_eq, hvb_eq]

/-! ### Part 3: Single-Tuple Off-Diagonal Phase Identity (`crt_single_kloosterman_eC` Wrapper) -/

lemma offdiag_single_tuple_phase_eq
    {N D₁ L_Q d₁ d₂ d₃ r₁ r₂ : ℕ} {Q₀ : ℝ} {h s : ℤ}
    (hD₁ : 1 ≤ D₁) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hd₃ : 1 ≤ d₃)
    (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (hne_r : r₂ ≠ r₁)
    (hd₁_r1 : d₁ < r₁) (hd₂_r1 : d₂ < r₁) (_hd₃_r1 : d₃ < r₁)
    (hd₁_r2 : d₁ < r₂) (_hd₂_r2 : d₂ < r₂) (hd₃_r2 : d₃ < r₂)
    (hcop12 : Nat.Coprime d₁ d₂) (hcop13 : Nat.Coprime d₁ d₃)
    (hsq2 : Squarefree d₂) (hsq3 : Squarefree d₃)
    (hN1 : Nat.Coprime d₁ N) (hN2 : Nat.Coprime d₂ N)
    (hgs : (Nat.gcd d₂ d₃ : ℤ) ∣ s)
    (hrs_eq : (r₂ : ℤ) = (r₁ : ℤ) + s * (d₁ : ℤ)) :
    let g := Nat.gcd d₂ d₃
    let d₂p := d₂ / g
    let d₃p := d₃ / g
    let m_L := g * d₂p * d₃p
    let L := d₁ * m_L
    let Q_a := d₃p * r₁
    let C_a : ℤ := - h * (N : ℤ) * (s / (g : ℤ)) * (zmodInvNat Q_a d₂p : ℤ)
    ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
      (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
      SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
      SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
      SwitchSqrt.eC (((h : ℝ) * (crtPairSol (d₁ * g) d₂p d₃p N r₁ r₂ : ℝ)) / (L : ℝ)) =
    (((L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
      (if IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q_a) then
        SwitchSqrt.weightKernel
          ((h : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ))
          ((h : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ))
          ((d₁ : ℝ) / (D₁ : ℝ)) *
        SwitchSqrt.eC (((C_a : ℝ) *
          (zmodInvInt Q_a ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_a : ℝ))
      else 0) := by
  intro g d₂p d₃p m_L L Q_a C_a
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left d₃ hd₂
  have hd2_eq : g * d₂p = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ d₃)
  have hd3_eq : g * d₃p = d₃ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₂ d₃)
  have hd2p_pos : 1 ≤ d₂p := Nat.div_pos (Nat.le_of_dvd hd₂ (Nat.gcd_dvd_left d₂ d₃)) hg_pos
  have hd3p_pos : 1 ≤ d₃p := Nat.div_pos (Nat.le_of_dvd hd₃ (Nat.gcd_dvd_right d₂ d₃)) hg_pos
  have hmL_pos : 1 ≤ m_L := Nat.mul_pos (Nat.mul_pos hg_pos hd2p_pos) hd3p_pos
  have hd1g_pos : 1 ≤ d₁ * g := Nat.mul_pos hd₁ hg_pos
  have hcop_23 : Nat.Coprime d₂p d₃p := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop_g2 : Nat.Coprime g d₂p := (Nat.squarefree_mul_iff.mp (hd2_eq ▸ hsq2)).1
  have hcop_g3 : Nat.Coprime g d₃p := (Nat.squarefree_mul_iff.mp (hd3_eq ▸ hsq3)).1
  have hcop_1_2p : Nat.Coprime d₁ d₂p :=
    Nat.Coprime.coprime_dvd_right ⟨g, hd2_eq.symm.trans (mul_comm _ _)⟩ hcop12
  have hcop_1_3p : Nat.Coprime d₁ d₃p :=
    Nat.Coprime.coprime_dvd_right ⟨g, hd3_eq.symm.trans (mul_comm _ _)⟩ hcop13
  have hcop_d1g_2p : Nat.Coprime (d₁ * g) d₂p := hcop_1_2p.mul_left hcop_g2
  have hcop_d1g_3p : Nat.Coprime (d₁ * g) d₃p := hcop_1_3p.mul_left hcop_g3
  have hcop_r1_d12 : Nat.Coprime r₁ ((d₁ * g) * d₂p) := by
    have hr1_1 : Nat.Coprime r₁ d₁ :=
      hr₁.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd₁ hd₁_r1)
    have hr1_2 : Nat.Coprime r₁ d₂ :=
      hr₁.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd₂ hd₂_r1)
    rw [mul_assoc, hd2_eq]; exact hr1_1.mul_right hr1_2
  have hcop_r2_d13 : Nat.Coprime r₂ ((d₁ * g) * d₃p) := by
    have hr2_1 : Nat.Coprime r₂ d₁ :=
      hr₂.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd₁ hd₁_r2)
    have hr2_3 : Nat.Coprime r₂ d₃ :=
      hr₂.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd₃ hd₃_r2)
    rw [mul_assoc, hd3_eq]; exact hr2_1.mul_right hr2_3
  have hN_d1g : Nat.Coprime N (d₁ * g) :=
    (hN1.mul_left (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left d₂ d₃) hN2)).symm
  set k₀ : ℤ := s / (g : ℤ)
  have hr_diff : (r₂ : ℤ) - (r₁ : ℤ) = k₀ * ((d₁ * g : ℕ) : ℤ) := by
    have hs_eq : (g : ℤ) * k₀ = s := Int.mul_ediv_cancel' hgs
    rw [hrs_eq]; push_cast; rw [← hs_eq]; ring
  have hrr_mod : r₁ % (d₁ * g) = r₂ % (d₁ * g) := by
    rw [← Int.natCast_inj, Int.natCast_emod, Int.natCast_emod]
    have : (r₂ : ℤ) = (r₁ : ℤ) + ((d₁ * g : ℕ) : ℤ) * k₀ := by linarith
    rw [this, Int.add_mul_emod_self_left]
  set m₀ := crtPairSol (d₁ * g) d₂p d₃p N r₁ r₂
  have hm₀_lt : m₀ < (d₁ * g) * d₂p * d₃p :=
    crtPairSol_lt hd1g_pos hd2p_pos hd3p_pos (hcop_d1g_3p.mul_left hcop_23) N r₁ r₂
  obtain ⟨hm1_mod, hm2_mod⟩ := (crtPairSol_iff hd1g_pos hd2p_pos hd3p_pos
    hcop_d1g_2p hcop_d1g_3p hcop_23 hcop_r1_d12 hcop_r2_d13 hN_d1g hm₀_lt).mpr ⟨hrr_mod, rfl⟩
  have hm1_dvd : (((d₁ * g) * d₂p : ℕ) : ℤ) ∣ ((m₀ : ℤ) * (r₁ : ℤ) - (N : ℤ)) := by
    simpa only [Nat.cast_mul] using nat_mod_eq_imp_int_sub_dvd hm1_mod
  have hm2_dvd : (((d₁ * g) * d₃p : ℕ) : ℤ) ∣ ((m₀ : ℤ) * (r₂ : ℤ) - (N : ℤ)) := by
    simpa only [Nat.cast_mul] using nat_mod_eq_imp_int_sub_dvd hm2_mod
  have hcop_A1_Qa : Nat.Coprime ((d₁ * g) * d₂p) Q_a :=
    (hcop_d1g_3p.mul_left hcop_23).mul_right hcop_r1_d12.symm
  have hr2_Qa : Nat.Coprime r₂ Q_a := by
    have hr2_3p : Nat.Coprime r₂ d₃p :=
      Nat.Coprime.coprime_dvd_right (dvd_mul_left d₃p (d₁ * g)) hcop_r2_d13
    have hr2_r1 : Nat.Coprime r₂ r₁ := (Nat.coprime_primes hr₂ hr₁).mpr hne_r
    exact hr2_3p.mul_right hr2_r1
  have hd2p_Qa : Nat.Coprime d₂p Q_a :=
    hcop_23.mul_right
      (Nat.Coprime.coprime_dvd_right (dvd_mul_left d₂p (d₁ * g)) hcop_r1_d12).symm
  have hcop_B_Qa : Nat.Coprime (d₂p * r₂) Q_a := hd2p_Qa.mul_left hr2_Qa
  have hcrt := crt_single_kloosterman_eC (h := h) hd1g_pos hd2p_pos hd3p_pos hr₁.one_le
    hm1_dvd hm2_dvd hr_diff hcop_A1_Qa hcop_B_Qa
  dsimp only at hcrt
  have hL_assoc : (d₁ * g) * d₂p * d₃p = L := by dsimp [L, m_L]; ring
  rw [hL_assoc] at hcrt
  have hQa_pos : 1 ≤ Q_a := Nat.mul_pos hd3p_pos hr₁.pos
  let _ : NeZero Q_a := ⟨by omega⟩
  have hu_x : IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q_a) := by
    rw [← hrs_eq, Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime r₂ Q_a).mpr hr2_Qa
  rw [ite_eq_left hu_x]
  have hinv_split :
      SwitchSqrt.eC ((- (h : ℝ) * (N : ℝ) * (k₀ : ℝ) *
        ((((d₂p * r₂ : ℕ) : ZMod Q_a)⁻¹).val : ℝ)) / (Q_a : ℝ)) =
      SwitchSqrt.eC (((C_a : ℝ) *
        (zmodInvInt Q_a ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_a : ℝ)) := by
    rw [zmodInvInt_eq, ← hrs_eq, Int.cast_natCast]
    set inv_prod : ℕ := (((d₂p * r₂ : ℕ) : ZMod Q_a)⁻¹).val
    set inv_r2 : ℕ := ((r₂ : ZMod Q_a)⁻¹).val
    have hu_2p : IsUnit (d₂p : ZMod Q_a) := (ZMod.isUnit_iff_coprime d₂p Q_a).mpr hd2p_Qa
    have hu_r2 : IsUnit (r₂ : ZMod Q_a) := (ZMod.isUnit_iff_coprime r₂ Q_a).mpr hr2_Qa
    have hdvd_Qa : (Q_a : ℤ) ∣
        ((inv_prod : ℤ) - (zmodInvNat Q_a d₂p : ℤ) * (inv_r2 : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      dsimp only [inv_prod, inv_r2]
      rw [zmodInvNat_eq]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hprod_u : IsUnit ((d₂p : ZMod Q_a) * (r₂ : ZMod Q_a)) := hu_2p.mul hu_r2
      apply hprod_u.mul_left_cancel
      rw [mul_zero, mul_sub]
      rw [ZMod.mul_inv_of_unit _ hprod_u]
      have h1 : ((d₂p : ZMod Q_a) * (r₂ : ZMod Q_a)) *
          ((d₂p : ZMod Q_a)⁻¹ * (r₂ : ZMod Q_a)⁻¹) =
          ((d₂p : ZMod Q_a) * (d₂p : ZMod Q_a)⁻¹) *
          ((r₂ : ZMod Q_a) * (r₂ : ZMod Q_a)⁻¹) := by ring
      rw [h1, ZMod.mul_inv_of_unit _ hu_2p, ZMod.mul_inv_of_unit _ hu_r2, mul_one, sub_self]
    obtain ⟨w, hw⟩ := hdvd_Qa
    apply SwitchSqrt.eC_eq_of_int_sub (k := (-h * (N : ℤ) * k₀) * w)
    have hQaR : (Q_a : ℝ) ≠ 0 := by exact_mod_cast (show Q_a ≠ 0 by omega)
    have hwR : (inv_prod : ℝ) - (zmodInvNat Q_a d₂p : ℝ) * (inv_r2 : ℝ) =
        (Q_a : ℝ) * (w : ℝ) := by exact_mod_cast hw
    have hCaR : (C_a : ℝ) = -(h : ℝ) * (N : ℝ) * (k₀ : ℝ) * (zmodInvNat Q_a d₂p : ℝ) := by
      dsimp only [C_a, k₀]; push_cast; ring
    rw [hCaR]
    push_cast
    field_simp [hQaR]
    linear_combination (-(h : ℝ) * (N : ℝ) * (k₀ : ℝ)) * hwR
  have hQa_eq : d₃p * r₁ = Q_a := rfl
  rw [hcrt, hQa_eq, hinv_split]
  have hwk_eq := bump_to_weightKernel_eq (D₁ := D₁) (d₁ := d₁) (m_L := m_L)
    (L_Q := L_Q) (r₁ := r₁) (N := N) (Q₀ := Q₀) h hD₁ hd₁ hmL_pos hr₁.one_le
  dsimp only at hwk_eq
  have hrearr :
      ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
        (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
        SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
        SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
        (SwitchSqrt.eC (((h : ℝ) * (N : ℝ)) / ((L : ℝ) * (r₁ : ℝ))) *
          SwitchSqrt.eC (((C_a : ℝ) *
            (zmodInvInt Q_a ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_a : ℝ))) =
      (((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
        (((L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
        SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ)) *
        SwitchSqrt.eC (-(h : ℝ) * Q₀ / ((d₁ * m_L : ℕ) : ℝ)) *
        SwitchSqrt.eC (((h : ℝ) * (N : ℝ)) / (((d₁ * m_L : ℕ) : ℝ) * (r₁ : ℝ)))) *
      SwitchSqrt.eC (((C_a : ℝ) *
        (zmodInvInt Q_a ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_a : ℝ)) := by
    dsimp only [L]
    generalize SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) = B0
    generalize SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ)) = BH
    generalize SwitchSqrt.eC (-(h : ℝ) * Q₀ / ((d₁ * m_L : ℕ) : ℝ)) = E1
    generalize SwitchSqrt.eC (((h : ℝ) * (N : ℝ)) / (((d₁ * m_L : ℕ) : ℝ) * (r₁ : ℝ))) = E2
    generalize SwitchSqrt.eC (((C_a : ℝ) *
      (zmodInvInt Q_a ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_a : ℝ)) = E3
    ring
  rw [hrearr, hwk_eq, mul_assoc]

/-! ### Part 4: Elementary Summation Helpers & `r₁ ∣ N` Off-Diagonal Bound -/

lemma sum_inv_sqrt_Icc_le (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (n : ℝ)) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
    have hpos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.succ_pos m)
    have hstep : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ) := by
      rw [div_le_iff₀ hpos]
      have hmul : Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 / 2 := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg m)]
        have hsq : (m : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ ((m : ℝ) + 1 / 2) ^ 2 := by
          push_cast; nlinarith
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      have hsq_self : Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) =
          (m : ℝ) + 1 := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]; push_cast; ring
      nlinarith
    linarith

lemma sum_inv_natAbs_Icc_le (S : ℕ) (R₂ : ℕ) (hR₂ : 1 ≤ R₂) (hS : S ≤ R₂) :
    (∑ s ∈ (Finset.Icc (-(S : ℤ)) (S : ℤ)).filter (fun s : ℤ => s ≠ 0),
      (1 : ℝ) / (s.natAbs : ℝ)) ≤
    2 * (Real.log (R₂ : ℝ) + 1) := by
  by_cases hS0 : S = 0
  · subst hS0
    have hemp : (Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ)).filter (fun s : ℤ => s ≠ 0) = ∅ := by
      ext s; simp
    rw [hemp, Finset.sum_empty]
    have : 0 ≤ Real.log (R₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hR₂)
    linarith
  · have hS1 : 1 ≤ S := Nat.one_le_iff_ne_zero.mpr hS0
    let Spos := Finset.Icc 1 S
    have hpart : (Finset.Icc (-(S : ℤ)) (S : ℤ)).filter (fun s : ℤ => s ≠ 0) =
        (Spos.image (fun n : ℕ => (n : ℤ))) ∪ (Spos.image (fun n : ℕ => -(n : ℤ))) := by
      ext s
      simp only [Spos, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hne⟩
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · right; exact ⟨s.natAbs, ⟨by omega, by omega⟩, by omega⟩
        · left; exact ⟨s.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨n, ⟨hn1, hnS⟩, rfl⟩ | ⟨n, ⟨hn1, hnS⟩, rfl⟩) <;> omega
    have hdisj : Disjoint (Spos.image (fun n : ℕ => (n : ℤ)))
        (Spos.image (fun n : ℕ => -(n : ℤ))) := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      obtain ⟨n₁, hn₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨n₂, hn₂, heq⟩ := Finset.mem_image.mp h2
      have := (Finset.mem_Icc.mp hn₁).1; have := (Finset.mem_Icc.mp hn₂).1; omega
    rw [hpart, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.cast_injective h),
      Finset.sum_image (fun a _ b _ h => Nat.cast_injective (neg_inj.mp h))]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    have hharm := SwitchSqrt.sum_inv_Icc_le_log_add_one S hS1
    have hlog : Real.log (S : ℝ) ≤ Real.log (R₂ : ℝ) :=
      Real.log_le_log (by exact_mod_cast hS1) (by exact_mod_cast hS)
    linarith

lemma sum_inv_sqrt_natAbs_Icc_le (S : ℕ) :
    (∑ s ∈ (Finset.Icc (-(S : ℤ)) (S : ℤ)).filter (fun s : ℤ => s ≠ 0),
      (1 : ℝ) / Real.sqrt (s.natAbs : ℝ)) ≤
    4 * Real.sqrt (S : ℝ) := by
  by_cases hS0 : S = 0
  · subst hS0
    have hemp : (Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ)).filter (fun s : ℤ => s ≠ 0) = ∅ := by
      ext s; simp
    rw [hemp, Finset.sum_empty]; simp
  · let Spos := Finset.Icc 1 S
    have hpart : (Finset.Icc (-(S : ℤ)) (S : ℤ)).filter (fun s : ℤ => s ≠ 0) =
        (Spos.image (fun n : ℕ => (n : ℤ))) ∪ (Spos.image (fun n : ℕ => -(n : ℤ))) := by
      ext s
      simp only [Spos, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hne⟩
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · right; exact ⟨s.natAbs, ⟨by omega, by omega⟩, by omega⟩
        · left; exact ⟨s.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨n, ⟨hn1, hnS⟩, rfl⟩ | ⟨n, ⟨hn1, hnS⟩, rfl⟩) <;> omega
    have hdisj : Disjoint (Spos.image (fun n : ℕ => (n : ℤ)))
        (Spos.image (fun n : ℕ => -(n : ℤ))) := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      obtain ⟨n₁, hn₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨n₂, hn₂, heq⟩ := Finset.mem_image.mp h2
      have := (Finset.mem_Icc.mp hn₁).1; have := (Finset.mem_Icc.mp hn₂).1; omega
    rw [hpart, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.cast_injective h),
      Finset.sum_image (fun a _ b _ h => Nat.cast_injective (neg_inj.mp h))]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    linarith [sum_inv_sqrt_Icc_le S]

lemma card_offdiag_r2_le
    {R₁ R₂ D₁ d₁ g r₁ : ℕ} (hD₁ : 1 ≤ D₁) (hd₁_gt : D₁ < 2 * d₁) (hg : 1 ≤ g)
    (hr₁_I : r₁ ∈ Finset.Ioc R₁ R₂) :
    let Ip := (Finset.Ioc R₁ R₂).filter Nat.Prime
    ((Ip.filter (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * g) = r₂ % (d₁ * g))).card : ℝ) ≤
      4 * ((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ) := by
  intro Ip
  set S_max : ℕ := 2 * (R₂ - R₁) / D₁
  let Sset := (Finset.Icc (-(S_max : ℤ)) (S_max : ℤ)).filter (fun k : ℤ => k ≠ 0)
  have hr₁_b := Finset.mem_Ioc.mp hr₁_I
  have hinj : (Ip.filter (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * g) = r₂ % (d₁ * g))).card ≤ Sset.card := by
    refine Finset.card_le_card_of_injOn (fun r₂ => ((r₂ : ℤ) - (r₁ : ℤ)) / ((d₁ * g : ℕ) : ℤ)) ?_ ?_
    · intro r₂ hr₂
      dsimp only
      have hf := Finset.mem_filter.mp hr₂
      have hr₂_b := Finset.mem_Ioc.mp (Finset.mem_filter.mp hf.1).1
      have hdvd : ((d₁ * g : ℕ) : ℤ) ∣ ((r₂ : ℤ) - (r₁ : ℤ)) :=
        nat_mod_eq_imp_int_sub_dvd hf.2.2.symm
      have heq := (Int.mul_ediv_cancel' hdvd).symm
      set k := ((r₂ : ℤ) - (r₁ : ℤ)) / ((d₁ * g : ℕ) : ℤ)
      have hk_ne : k ≠ 0 := by
        intro h0; rw [h0, mul_zero] at heq; exact hf.2.1 (by omega)
      have hk_abs : k.natAbs ≤ S_max := by
        dsimp only [S_max]
        refine (Nat.le_div_iff_mul_le hD₁).mpr ?_
        have h1 : ((r₂ : ℤ) - (r₁ : ℤ)).natAbs = d₁ * g * k.natAbs := by
          conv_lhs => rw [heq]; rw [Int.natAbs_mul, Int.natAbs_natCast]
        have h2 : ((r₂ : ℤ) - (r₁ : ℤ)).natAbs ≤ R₂ - R₁ := by omega
        have h3 : d₁ * 1 ≤ d₁ * g := Nat.mul_le_mul_left d₁ hg
        nlinarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, hk_ne⟩
      rcases Int.natAbs_eq k with hq | hq <;> omega
    · intro a ha b hb heq
      dsimp only at heq
      have hda := nat_mod_eq_imp_int_sub_dvd (Finset.mem_filter.mp ha).2.2.symm
      have hdb := nat_mod_eq_imp_int_sub_dvd (Finset.mem_filter.mp hb).2.2.symm
      have h1 := Int.mul_ediv_cancel' hda
      have h2 := Int.mul_ediv_cancel' hdb
      rw [heq] at h1
      have : (a : ℤ) - (r₁ : ℤ) = (b : ℤ) - (r₁ : ℤ) := h1.symm.trans h2
      omega
  have hcard_S : Sset.card ≤ 2 * S_max := by
    have hnn : (0 : ℤ) ≤ (S_max : ℤ) := Nat.cast_nonneg S_max
    have h0m : (0 : ℤ) ∈ Finset.Icc (-(S_max : ℤ)) (S_max : ℤ) :=
      Finset.mem_Icc.mpr ⟨neg_nonpos.mpr hnn, hnn⟩
    have heq : Sset = (Finset.Icc (-(S_max : ℤ)) (S_max : ℤ)).erase 0 := by
      ext x; simp [Sset, and_comm]
    rw [heq, Finset.card_erase_of_mem h0m]
    simp only [Int.card_Icc]; omega
  have hS_le : (S_max : ℝ) ≤ 2 * ((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ) := by
    have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
    rw [le_div_iff₀ hD1_pos]
    have h1 : S_max * D₁ ≤ 2 * (R₂ - R₁) := Nat.div_mul_le_self _ _
    have h2 : ((S_max * D₁ : ℕ) : ℝ) ≤ ((2 * (R₂ - R₁) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2; linarith
  calc ((Ip.filter (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * g) = r₂ % (d₁ * g))).card : ℝ)
      ≤ (Sset.card : ℝ) := by exact_mod_cast hinj
    _ ≤ ((2 * S_max : ℕ) : ℝ) := by exact_mod_cast hcard_S
    _ = 2 * (S_max : ℝ) := by push_cast; ring
    _ ≤ 2 * (2 * ((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)) := by linarith
    _ = 4 * ((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ) := by ring

/-- Off-diagonal bound for `r₁ ∈ Ip` dividing `N` (`≤ 2` primes by `card_primes_gt_dvd_le_two`). -/
lemma offdiag_divN_part_le :
    ∃ C_divN : ℝ, 0 < C_divN ∧
    ∀ (N R₁ R₂ Q₁ Q₂ D₁ B : ℕ) (S₂ : Finset ℕ) (Hfn : ℕ → ℕ)
      (β : ℕ → ℝ) (Q₀ M_β X_scale : ℝ),
      1 ≤ N → N < R₁ ^ 3 → 1 ≤ D₁ → 1 ≤ B → R₁ < R₂ → Q₁ < Q₂ → 1 ≤ X_scale →
      0 ≤ M_β → (∀ d₂ ∈ S₂, |β d₂| ≤ M_β) →
      S₂ ⊆ (Finset.Icc 1 B).filter (fun d => Odd d ∧ Squarefree d ∧ Nat.Coprime d N) →
      (∀ m_L ∈ Finset.Icc 1 (B ^ 2),
        (Hfn m_L : ℝ) ≤ (3 * (D₁ : ℝ) * (m_L : ℝ) / ((Q₂ - Q₁ : ℕ) : ℝ)) * X_scale) →
      let Ip := (Finset.Ioc R₁ R₂).filter Nat.Prime
      let L_Q := Q₂ - Q₁
      let D₁_supp := (Finset.Icc 1 (3 * D₁)).filter (fun d₁ => Odd d₁ ∧ Nat.Coprime d₁ N)
      ‖∑ d₁ ∈ D₁_supp, ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
        ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          ((β d₂ * β d₃ : ℝ) : ℂ) *
          (let g := Nat.gcd d₂ d₃
           let d₂p := d₂ / g
           let d₃p := d₃ / g
           let m_L := g * d₂p * d₃p
           let L := d₁ * m_L
           let Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
           (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
             ∑ h ∈ Hset,
               SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                 SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                 ∑ r₁ ∈ Ip.filter (fun r₁ => r₁ ∣ N),
                   ∑ r₂ ∈ Ip.filter (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * g) = r₂ % (d₁ * g)),
                     SwitchSqrt.eC (((h : ℝ) *
                       (crtPairSol (d₁ * g) d₂p d₃p N r₁ r₂ : ℝ)) / (L : ℝ)))‖ ≤
        C_divN * M_β ^ 2 * X_scale * (B : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) := by
  obtain ⟨M_hat, hM_hat, _, hhat0, _, _⟩ := SwitchSqrt.bumpHat_deriv_bounds
  refine ⟨300 * M_hat, by positivity, ?_⟩
  intro N R₁ R₂ Q₁ Q₂ D₁ B S₂ Hfn β Q₀ M_β X_scale
    hN hcube hD₁ hB hR hQ hX hMβ hβ_bd hS₂_sub hH_bd Ip L_Q D₁_supp
  have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁
  have hLQ_pos : (0 : ℝ) < (L_Q : ℝ) := by dsimp [L_Q]; exact_mod_cast (show 0 < Q₂ - Q₁ by omega)
  have hcard_r1 : ((Ip.filter (fun r₁ => r₁ ∣ N)).card : ℝ) ≤ 2 := by
    exact_mod_cast card_primes_gt_dvd_le_two hN hcube Ip
      (fun r hr => ⟨(Finset.mem_filter.mp hr).2, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1⟩)
  have hcard_S2 : ∀ d₁ : ℕ, ((S₂.filter (Nat.Coprime d₁)).card : ℝ) ≤ (B : ℝ) := by
    intro d₁
    have h1 : (S₂.filter (Nat.Coprime d₁)).card ≤ B :=
      ((Finset.card_filter_le _ _).trans (Finset.card_le_card hS₂_sub)).trans
        ((Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc]))
    exact_mod_cast h1
  set K_d1 : ℝ := 96 * M_hat * M_β ^ 2 * X_scale * (B : ℝ) ^ 2 *
    ((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)
  have hKd1_nn : 0 ≤ K_d1 := by dsimp only [K_d1]; positivity
  have hper_d1 : ∀ d₁ ∈ D₁_supp,
      ‖((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
        ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          ((β d₂ * β d₃ : ℝ) : ℂ) *
          (let g := Nat.gcd d₂ d₃
           let d₂p := d₂ / g
           let d₃p := d₃ / g
           let m_L := g * d₂p * d₃p
           let L := d₁ * m_L
           let Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
           (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
             ∑ h ∈ Hset,
               SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                 SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                 ∑ r₁ ∈ Ip.filter (fun r₁ => r₁ ∣ N),
                   ∑ r₂ ∈ Ip.filter (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * g) = r₂ % (d₁ * g)),
                     SwitchSqrt.eC (((h : ℝ) *
                       (crtPairSol (d₁ * g) d₂p d₃p N r₁ r₂ : ℝ)) / (L : ℝ)))‖ ≤ K_d1 := by
    intro d₁ hd₁
    by_cases hsmall : 2 * d₁ ≤ D₁
    · have hb0 : SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) = 0 := by
        apply SwitchSqrt.bumpFun_eq_zero_of_le
        rw [div_le_iff₀ hD1_pos]
        have : (2 : ℝ) * (d₁ : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hsmall
        linarith
      rw [hb0, Complex.ofReal_zero, zero_mul, norm_zero]
      exact hKd1_nn
    · push Not at hsmall
      have hd₁_pos : 1 ≤ d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (SwitchSqrt.bumpFun_le_one _)).trans ?_
      set K_23 : ℝ := 96 * M_hat * M_β ^ 2 * X_scale * ((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)
      have hK23_nn : 0 ≤ K_23 := by dsimp only [K_23]; positivity
      have hper_23 : ∀ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∀ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          ‖((β d₂ * β d₃ : ℝ) : ℂ) *
            (let g := Nat.gcd d₂ d₃
             let d₂p := d₂ / g
             let d₃p := d₃ / g
             let m_L := g * d₂p * d₃p
             let L := d₁ * m_L
             let Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
             (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
               ∑ h ∈ Hset,
                 SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                   SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                   ∑ r₁ ∈ Ip.filter (fun r₁ => r₁ ∣ N),
                     ∑ r₂ ∈ Ip.filter (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * g) = r₂ % (d₁ * g)),
                       SwitchSqrt.eC (((h : ℝ) *
                         (crtPairSol (d₁ * g) d₂p d₃p N r₁ r₂ : ℝ)) / (L : ℝ)))‖ ≤ K_23 := by
        intro d₂ hd₂ d₃ hd₃
        have hd₂_I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hS₂_sub (Finset.mem_filter.mp hd₂).1)).1
        have hd₃_I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hS₂_sub (Finset.mem_filter.mp hd₃).1)).1
        set g := Nat.gcd d₂ d₃
        have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left d₃ hd₂_I.1
        set m_L := g * (d₂ / g) * (d₃ / g)
        have hmL_eq : m_L = d₂ * (d₃ / g) := by
          dsimp [m_L]; rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ d₃)]
        have hmL_pos : 1 ≤ m_L := by
          rw [hmL_eq]
          exact Nat.mul_pos hd₂_I.1 (Nat.div_pos (Nat.le_of_dvd hd₃_I.1 (Nat.gcd_dvd_right _ _)) hg_pos)
        have hmL_le : m_L ≤ B ^ 2 := by
          rw [hmL_eq, sq]; exact Nat.mul_le_mul hd₂_I.2 ((Nat.div_le_self _ _).trans hd₃_I.2)
        set L := d₁ * m_L
        set H := Hfn m_L
        set Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
        have hper_h : ∀ h ∈ Hset,
            ‖SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
              SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
              ∑ r₁ ∈ Ip.filter (fun r₁ => r₁ ∣ N),
                ∑ r₂ ∈ Ip.filter (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * g) = r₂ % (d₁ * g)),
                  SwitchSqrt.eC (((h : ℝ) *
                    (crtPairSol (d₁ * g) (d₂ / g) (d₃ / g) N r₁ r₂ : ℝ)) / (L : ℝ))‖ ≤
            M_hat * (8 * ((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)) := by
          intro h _
          rw [norm_mul, norm_mul, SwitchSqrt.norm_eC, mul_one]
          refine mul_le_mul (hhat0 _) ?_ (norm_nonneg _) hM_hat.le
          have hper_r1 : ∀ r₁ ∈ Ip.filter (fun r₁ => r₁ ∣ N),
              ‖∑ r₂ ∈ Ip.filter (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * g) = r₂ % (d₁ * g)),
                SwitchSqrt.eC (((h : ℝ) *
                  (crtPairSol (d₁ * g) (d₂ / g) (d₃ / g) N r₁ r₂ : ℝ)) / (L : ℝ))‖ ≤
              4 * ((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ) := by
            intro r₁ hr₁
            have hr₁_I := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).1
            refine (norm_sum_le _ _).trans ?_
            have h1 : ∀ r₂ ∈ Ip.filter (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * g) = r₂ % (d₁ * g)),
                ‖SwitchSqrt.eC (((h : ℝ) *
                  (crtPairSol (d₁ * g) (d₂ / g) (d₃ / g) N r₁ r₂ : ℝ)) / (L : ℝ))‖ ≤ 1 :=
              fun _ _ => (SwitchSqrt.norm_eC _).le
            refine (Finset.sum_le_sum h1).trans ?_
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact card_offdiag_r2_le hD₁ hsmall hg_pos hr₁_I
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper_r1).trans ?_)
          rw [Finset.sum_const, nsmul_eq_mul]
          calc ((Ip.filter (fun r₁ => r₁ ∣ N)).card : ℝ) * (4 * ((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ))
              ≤ 2 * (4 * ((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)) :=
                mul_le_mul_of_nonneg_right hcard_r1 (by positivity)
            _ = 8 * ((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ) := by ring
        have hcard_H : (Hset.card : ℝ) ≤ 2 * (H : ℝ) := by
          have hnn : (0 : ℤ) ≤ (H : ℤ) := Nat.cast_nonneg H
          have h0m : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) :=
            Finset.mem_Icc.mpr ⟨neg_nonpos.mpr hnn, hnn⟩
          have heq : Hset = (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0 := by
            ext x; simp [Hset, and_comm]
          have hnat : Hset.card ≤ 2 * H := by
            rw [heq, Finset.card_erase_of_mem h0m]; simp only [Int.card_Icc]; omega
          exact (by exact_mod_cast hnat : (Hset.card : ℝ) ≤ ((2 * H : ℕ) : ℝ)).trans_eq
            (by push_cast; ring)
        have hLH : ((L_Q : ℝ) / (L : ℝ)) * (2 * (H : ℝ)) ≤ 12 * X_scale := by
          have hH_le := hH_bd m_L (Finset.mem_Icc.mpr ⟨hmL_pos, hmL_le⟩)
          have hd1_R : (D₁ : ℝ) / 2 ≤ (d₁ : ℝ) := by
            have : (D₁ : ℝ) + 1 ≤ 2 * (d₁ : ℝ) := by
              exact_mod_cast (show D₁ + 1 ≤ 2 * d₁ by omega)
            linarith
          have hd1_pos_R : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁_pos
          have hmL_pos_R : (0 : ℝ) < (m_L : ℝ) := by exact_mod_cast hmL_pos
          have hratio : (D₁ : ℝ) / (d₁ : ℝ) ≤ 2 := by rw [div_le_iff₀ hd1_pos_R]; linarith
          calc ((L_Q : ℝ) / (L : ℝ)) * (2 * (H : ℝ))
              ≤ ((L_Q : ℝ) / ((d₁ : ℝ) * (m_L : ℝ))) *
                  (2 * ((3 * (D₁ : ℝ) * (m_L : ℝ) / (L_Q : ℝ)) * X_scale)) := by
                have hL_eq : (L : ℝ) = (d₁ : ℝ) * (m_L : ℝ) := by dsimp [L]; push_cast; rfl
                rw [hL_eq]
                exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 6 * ((D₁ : ℝ) / (d₁ : ℝ)) * X_scale := by
                field_simp [hLQ_pos.ne', hd1_pos_R.ne', hmL_pos_R.ne']; ring
            _ ≤ 6 * 2 * X_scale :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = 12 * X_scale := by ring
        have hβ23 : |β d₂ * β d₃| ≤ M_β ^ 2 := by
          rw [abs_mul]
          exact (mul_le_mul (hβ_bd d₂ (Finset.mem_filter.mp hd₂).1)
            (hβ_bd d₃ (Finset.mem_filter.mp hd₃).1) (abs_nonneg _) hMβ).trans_eq (by ring)
        dsimp only
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (show 0 ≤ (L_Q : ℝ) / (L : ℝ) by positivity)]
        have hsum_H :
            ‖∑ h ∈ Hset,
              SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                ∑ r₁ ∈ Ip.filter (fun r₁ => r₁ ∣ N),
                  ∑ r₂ ∈ Ip.filter (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * g) = r₂ % (d₁ * g)),
                    SwitchSqrt.eC (((h : ℝ) *
                      (crtPairSol (d₁ * g) (d₂ / g) (d₃ / g) N r₁ r₂ : ℝ)) / (L : ℝ))‖ ≤
            (2 * (H : ℝ)) * (M_hat * (8 * ((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ))) := by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper_h).trans ?_)
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard_H (by positivity)
        calc |β d₂ * β d₃| * (((L_Q : ℝ) / (L : ℝ)) *
              ‖∑ h ∈ Hset,
                SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                  SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                  ∑ r₁ ∈ Ip.filter (fun r₁ => r₁ ∣ N),
                    ∑ r₂ ∈ Ip.filter (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * g) = r₂ % (d₁ * g)),
                      SwitchSqrt.eC (((h : ℝ) *
                        (crtPairSol (d₁ * g) (d₂ / g) (d₃ / g) N r₁ r₂ : ℝ)) / (L : ℝ))‖)
            ≤ M_β ^ 2 * (((L_Q : ℝ) / (L : ℝ)) *
                ((2 * (H : ℝ)) * (M_hat * (8 * ((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ))))) :=
              mul_le_mul hβ23
                (mul_le_mul_of_nonneg_left hsum_H
                  (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
                (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (norm_nonneg _))
                (sq_nonneg _)
          _ = M_β ^ 2 * (M_hat * (8 * ((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ))) *
                (((L_Q : ℝ) / (L : ℝ)) * (2 * (H : ℝ))) := by ring
          _ ≤ M_β ^ 2 * (M_hat * (8 * ((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ))) * (12 * X_scale) :=
              mul_le_mul_of_nonneg_left hLH (by positivity)
          _ = K_23 := by dsimp only [K_23]; ring
      have hper_2 : ∀ d₂ ∈ S₂.filter (Nat.Coprime d₁),
          ‖∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
            ((β d₂ * β d₃ : ℝ) : ℂ) *
            (let g := Nat.gcd d₂ d₃
             let d₂p := d₂ / g
             let d₃p := d₃ / g
             let m_L := g * d₂p * d₃p
             let L := d₁ * m_L
             let Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
             (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
               ∑ h ∈ Hset,
                 SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                   SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                   ∑ r₁ ∈ Ip.filter (fun r₁ => r₁ ∣ N),
                     ∑ r₂ ∈ Ip.filter (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * g) = r₂ % (d₁ * g)),
                       SwitchSqrt.eC (((h : ℝ) *
                         (crtPairSol (d₁ * g) d₂p d₃p N r₁ r₂ : ℝ)) / (L : ℝ)))‖ ≤
          (B : ℝ) * K_23 := by
        intro d₂ hd₂
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (hper_23 d₂ hd₂)).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcard_S2 d₁) hK23_nn
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper_2).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      calc ((S₂.filter (Nat.Coprime d₁)).card : ℝ) * ((B : ℝ) * K_23)
          ≤ (B : ℝ) * ((B : ℝ) * K_23) :=
            mul_le_mul_of_nonneg_right (hcard_S2 d₁) (mul_nonneg (Nat.cast_nonneg _) hK23_nn)
        _ = K_d1 := by dsimp only [K_d1, K_23]; ring
  have hcard_D1 : (D₁_supp.card : ℝ) ≤ 3 * (D₁ : ℝ) := by
    have h1 : D₁_supp.card ≤ 3 * D₁ :=
      (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])
    exact (by exact_mod_cast h1 : (D₁_supp.card : ℝ) ≤ ((3 * D₁ : ℕ) : ℝ)).trans_eq
      (by push_cast; ring)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper_d1).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (D₁_supp.card : ℝ) * K_d1
      ≤ (3 * (D₁ : ℝ)) * K_d1 := mul_le_mul_of_nonneg_right hcard_D1 hKd1_nn
    _ = 288 * M_hat * M_β ^ 2 * X_scale * (B : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) := by
        dsimp only [K_d1]; field_simp [hD1_pos.ne']; ring
    _ ≤ 300 * M_hat * M_β ^ 2 * X_scale * (B : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) := by
        have : 0 ≤ M_hat * M_β ^ 2 * X_scale * (B : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) := by positivity
        nlinarith

end WeakChen17693
