import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinarySound.BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Data.BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinCore.BuchstabSwitchingK2.FiniteSlabs.PrimeGridMidSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinCore.BuchstabSwitchingK2.FiniteSlabs.PureGRHSchoenfeld
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18SmallSound.BuchstabSwitchingK2.FiniteSlabs.Bins18SoundCommon
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18GrhChecker.BuchstabSwitchingK2.FiniteSlabs.Bins18GrhCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18GrhSound.BuchstabSwitchingK2.FiniteSlabs.Bins18GrhConstants

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas. Adapted for Goldbach Proofs.
Source BuchstabSwitchingK2/FiniteSlabs/Bins18Sound.lean, release/v3.0.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Sound
open scoped BigOperators
open BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

noncomputable def sci36Val (s : Sci36) : ℝ :=
  (s.mant : ℝ) * (10 : ℝ) ^ s.exp10

lemma normSciUp36_ge (m : ℕ) (e : ℤ) :
    (m : ℝ) * (10 : ℝ) ^ e ≤ sci36Val (normSciUp36 m e) := by
  unfold normSciUp36 sci36Val
  split_ifs
  · dsimp only
    have h10 : (10 : ℝ) ≠ 0 := by norm_num
    have hcd := le_ceilDiv36_real m 10 (by decide)
    rw [zpow_add_one₀ h10]
    have hpow : (0 : ℝ) ≤ (10 : ℝ) ^ e := zpow_nonneg (by norm_num) _
    have hmul : ((m : ℝ) / (10 : ℝ)) * ((10 : ℝ) ^ e * (10 : ℝ)) = (m : ℝ) * (10 : ℝ) ^ e := by
      field_simp [h10]
    rw [← hmul]
    exact mul_le_mul_of_nonneg_right hcd (mul_nonneg hpow (by norm_num))
  · exact le_rfl

lemma normSciDown36_ge (m : ℕ) (e : ℤ) :
    (m : ℝ) * (10 : ℝ) ^ e ≤ sci36Val (normSciDown36 m e) := by
  unfold normSciDown36 sci36Val
  split_ifs
  · dsimp only
    have h10 : (10 : ℝ) ≠ 0 := by norm_num
    rw [zpow_sub_one₀ h10]
    push_cast
    have heq : (m : ℝ) * (10 : ℝ) * ((10 : ℝ) ^ e * (10 : ℝ)⁻¹) = (m : ℝ) * (10 : ℝ) ^ e := by
      field_simp [h10]
    rw [heq]
  · exact le_rfl

lemma stepEv36_le {x y : ℝ} {eHi : ℕ} {ev : Sci36}
    (hx : Real.exp x ≤ sci36Val ev) (hy : Real.exp y ≤ (eHi : ℝ) / (M36 : ℝ)) :
    Real.exp (x + y) ≤ sci36Val (stepEv36 eHi ev) := by
  unfold stepEv36
  have hM36_nat : 0 < M36 := by unfold M36; decide
  have hM36_pos : (0 : ℝ) < (M36 : ℝ) := Nat.cast_pos.mpr hM36_nat
  have h1 : Real.exp (x + y) ≤ ((ev.mant * eHi : ℕ) : ℝ) / (M36 : ℝ) * (10 : ℝ) ^ ev.exp10 := by
    rw [Real.exp_add]
    have hm := mul_le_mul hx hy (Real.exp_pos y).le (by unfold sci36Val; positivity)
    unfold sci36Val at hm
    push_cast
    have hrw : (ev.mant : ℝ) * (10 : ℝ) ^ ev.exp10 * ((eHi : ℝ) / (M36 : ℝ)) =
        (ev.mant : ℝ) * (eHi : ℝ) / (M36 : ℝ) * (10 : ℝ) ^ ev.exp10 := by ring
    linarith
  have hcd := le_ceilDiv36_real (ev.mant * eHi) M36 hM36_nat
  have h2 := mul_le_mul_of_nonneg_right hcd (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) ev.exp10)
  exact (h1.trans h2).trans (normSciUp36_ge _ _)

lemma stepEm36_le {x y : ℝ} {em2Hi : ℕ} {em : Sci36}
    (hx : Real.exp x ≤ sci36Val em) (hy : Real.exp y ≤ (em2Hi : ℝ) / (M36 : ℝ)) :
    Real.exp (x + y) ≤ sci36Val (stepEm36 em2Hi em) := by
  unfold stepEm36
  have hM36_nat : 0 < M36 := by unfold M36; decide
  have h1 : Real.exp (x + y) ≤ ((em.mant * em2Hi : ℕ) : ℝ) / (M36 : ℝ) * (10 : ℝ) ^ em.exp10 := by
    rw [Real.exp_add]
    have hm := mul_le_mul hx hy (Real.exp_pos y).le (by unfold sci36Val; positivity)
    unfold sci36Val at hm
    push_cast
    have hrw : (em.mant : ℝ) * (10 : ℝ) ^ em.exp10 * ((em2Hi : ℝ) / (M36 : ℝ)) =
        (em.mant : ℝ) * (em2Hi : ℝ) / (M36 : ℝ) * (10 : ℝ) ^ em.exp10 := by ring
    linarith
  have hcd := le_ceilDiv36_real (em.mant * em2Hi) M36 hM36_nat
  have h2 := mul_le_mul_of_nonneg_right hcd (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) em.exp10)
  exact (h1.trans h2).trans (normSciDown36_ge _ _)

lemma log_one_add_le_deg13 {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤
      t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 - t ^ 6 / 6 +
      t ^ 7 / 7 - t ^ 8 / 8 + t ^ 9 / 9 - t ^ 10 / 10 + t ^ 11 / 11 -
      t ^ 12 / 12 + t ^ 13 / 13 := by
  let F : ℝ → ℝ := fun u =>
    u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 + u ^ 5 / 5 - u ^ 6 / 6 +
    u ^ 7 / 7 - u ^ 8 / 8 + u ^ 9 / 9 - u ^ 10 / 10 + u ^ 11 / 11 -
    u ^ 12 / 12 + u ^ 13 / 13 - Real.log (1 + u)
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (u ^ 13 / (1 + u)) u := by
    intro u hu
    have hu1 : (1 : ℝ) + u ≠ 0 := by linarith [Set.mem_Ici.mp hu]
    have hlog : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + u)) u := by
      have h1 : HasDerivAt (fun x => (1 : ℝ) + x) 1 u := (hasDerivAt_id u).const_add 1
      simpa using h1.log hu1
    have hp : HasDerivAt (fun x =>
        x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 - x ^ 6 / 6 +
        x ^ 7 / 7 - x ^ 8 / 8 + x ^ 9 / 9 - x ^ 10 / 10 + x ^ 11 / 11 -
        x ^ 12 / 12 + x ^ 13 / 13)
        (1 - u + u ^ 2 - u ^ 3 + u ^ 4 - u ^ 5 + u ^ 6 - u ^ 7 + u ^ 8 - u ^ 9 + u ^ 10 - u ^ 11 + u ^ 12) u := by
      have d1 := hasDerivAt_id u
      have d2 := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
      have d3 := (hasDerivAt_pow 3 u).div_const (3 : ℝ)
      have d4 := (hasDerivAt_pow 4 u).div_const (4 : ℝ)
      have d5 := (hasDerivAt_pow 5 u).div_const (5 : ℝ)
      have d6 := (hasDerivAt_pow 6 u).div_const (6 : ℝ)
      have d7 := (hasDerivAt_pow 7 u).div_const (7 : ℝ)
      have d8 := (hasDerivAt_pow 8 u).div_const (8 : ℝ)
      have d9 := (hasDerivAt_pow 9 u).div_const (9 : ℝ)
      have d10 := (hasDerivAt_pow 10 u).div_const (10 : ℝ)
      have d11 := (hasDerivAt_pow 11 u).div_const (11 : ℝ)
      have d12 := (hasDerivAt_pow 12 u).div_const (12 : ℝ)
      have d13 := (hasDerivAt_pow 13 u).div_const (13 : ℝ)
      have hcomb := ((((((((((((d1.sub d2).add d3).sub d4).add d5).sub d6).add d7).sub d8).add d9).sub d10).add d11).sub d12).add d13)
      refine hcomb.congr_deriv ?_
      push_cast; ring
    refine (hp.sub hlog).congr_deriv ?_
    field_simp [hu1]
    ring
  have hmono : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      rw [(hderiv u hu0).deriv]
      positivity
  have h0t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  dsimp [F] at h0t
  simp only [add_zero, Real.log_one] at h0t
  norm_num at h0t
  linarith

lemma logOddHi36_deg13_le {k : ℕ} (hk : 1 ≤ k) :
    Real.log (1 + 1 / (k : ℝ)) ≤ (logOddHi36 k 6 1 k 0 : ℝ) / (M36 : ℝ) := by
  have hM36_pos : (0 : ℝ) < (M36 : ℝ) := by unfold M36; norm_num
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by lia)
  have ht := log_one_add_le_deg13 (t := 1 / (k : ℝ)) (by positivity)
  have hce : ∀ d kp : ℕ, 0 < d * kp → (M36 : ℝ) / ((d * kp : ℕ) : ℝ) ≤ (ceilDiv36 M36 (d * kp) : ℝ) :=
    fun d kp hp => le_ceilDiv36_real M36 (d * kp) hp
  have hfl : ∀ d kp : ℕ, 0 < d * kp → ((M36 / (d * kp) : ℕ) : ℝ) ≤ (M36 : ℝ) / ((d * kp : ℕ) : ℝ) :=
    fun d kp hp => nat_div_real_le M36 (d * kp) hp
  have hk_pos : 0 < k := by lia
  have h1 := hce 1 k (by positivity)
  have h2 := hfl 2 (k * k) (by positivity)
  have h3 := hce 3 (k * k * k) (by positivity)
  have h4 := hfl 4 (k * k * k * k) (by positivity)
  have h5 := hce 5 (k * k * k * k * k) (by positivity)
  have h6 := hfl 6 (k * k * k * k * k * k) (by positivity)
  have h7 := hce 7 (k * k * k * k * k * k * k) (by positivity)
  have h8 := hfl 8 (k * k * k * k * k * k * k * k) (by positivity)
  have h9 := hce 9 (k * k * k * k * k * k * k * k * k) (by positivity)
  have h10 := hfl 10 (k * k * k * k * k * k * k * k * k * k) (by positivity)
  have h11 := hce 11 (k * k * k * k * k * k * k * k * k * k * k) (by positivity)
  have h12 := hfl 12 (k * k * k * k * k * k * k * k * k * k * k * k) (by positivity)
  have h13 := hce 13 (k * k * k * k * k * k * k * k * k * k * k * k * k) (by positivity)
  rw [le_div_iff₀ hM36_pos]
  unfold logOddHi36
  dsimp only
  unfold logOddHi36; dsimp only
  unfold logOddHi36; dsimp only
  unfold logOddHi36; dsimp only
  unfold logOddHi36; dsimp only
  unfold logOddHi36; dsimp only
  unfold logOddHi36
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, zero_add]
  have hmul := mul_le_mul_of_nonneg_right ht hM36_pos.le
  have hpow :
      ((1 / (k : ℝ)) - (1 / (k : ℝ)) ^ 2 / 2 + (1 / (k : ℝ)) ^ 3 / 3 - (1 / (k : ℝ)) ^ 4 / 4 +
       (1 / (k : ℝ)) ^ 5 / 5 - (1 / (k : ℝ)) ^ 6 / 6 + (1 / (k : ℝ)) ^ 7 / 7 - (1 / (k : ℝ)) ^ 8 / 8 +
       (1 / (k : ℝ)) ^ 9 / 9 - (1 / (k : ℝ)) ^ 10 / 10 + (1 / (k : ℝ)) ^ 11 / 11 - (1 / (k : ℝ)) ^ 12 / 12 +
       (1 / (k : ℝ)) ^ 13 / 13) * (M36 : ℝ) =
      (M36 : ℝ) / ((1 * k : ℕ) : ℝ) - (M36 : ℝ) / ((2 * (k * k) : ℕ) : ℝ) +
      (M36 : ℝ) / ((3 * (k * k * k) : ℕ) : ℝ) - (M36 : ℝ) / ((4 * (k * k * k * k) : ℕ) : ℝ) +
      (M36 : ℝ) / ((5 * (k * k * k * k * k) : ℕ) : ℝ) - (M36 : ℝ) / ((6 * (k * k * k * k * k * k) : ℕ) : ℝ) +
      (M36 : ℝ) / ((7 * (k * k * k * k * k * k * k) : ℕ) : ℝ) - (M36 : ℝ) / ((8 * (k * k * k * k * k * k * k * k) : ℕ) : ℝ) +
      (M36 : ℝ) / ((9 * (k * k * k * k * k * k * k * k * k) : ℕ) : ℝ) - (M36 : ℝ) / ((10 * (k * k * k * k * k * k * k * k * k * k) : ℕ) : ℝ) +
      (M36 : ℝ) / ((11 * (k * k * k * k * k * k * k * k * k * k * k) : ℕ) : ℝ) - (M36 : ℝ) / ((12 * (k * k * k * k * k * k * k * k * k * k * k * k) : ℕ) : ℝ) +
      (M36 : ℝ) / ((13 * (k * k * k * k * k * k * k * k * k * k * k * k * k) : ℕ) : ℝ) := by
    push_cast; field_simp [hkR.ne']
  linarith only [hmul, hpow, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

lemma sci36Val_eq_div_pow10 {s : Sci36} (he : s.exp10 ≤ -36) :
    sci36Val s = (s.mant : ℝ) / ((M36 : ℝ) * (10 : ℝ) ^ (-36 - s.exp10).toNat) := by
  unfold sci36Val
  have h10 : (10 : ℝ) ≠ 0 := by norm_num
  have hM36 : (M36 : ℝ) = (10 : ℝ) ^ (36 : ℕ) := by unfold M36; norm_num
  have hsh : ((-36 - s.exp10).toNat : ℤ) = -36 - s.exp10 := Int.toNat_of_nonneg (by lia)
  have hpow : (10 : ℝ) ^ s.exp10 = ((M36 : ℝ) * (10 : ℝ) ^ (-36 - s.exp10).toNat)⁻¹ := by
    rw [hM36, ← pow_add, ← zpow_natCast, ← zpow_neg]
    congr 1; push_cast; rw [hsh]; ring
  rw [hpow, div_eq_mul_inv]


end BuchstabSwitchingK2.FiniteSlabs.Bins18Sound
