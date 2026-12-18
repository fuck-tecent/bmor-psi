import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Adapted for arbitrary finite fields from WeilLFunction by CGandGameEngineLearner
in goldbach-proofs, revision a072e191a07007f91e275db3e3d1749b639c61e7,
Apache-2.0, via BlomerPascadi2026BilinearKloostermanExceptional. -/
namespace GHThree
noncomputable section
open Polynomial Finset BigOperators
open scoped Classical
lemma logDeriv_mul_eq {A B : PowerSeries ℂ}
    (hA : PowerSeries.constantCoeff A ≠ 0) (hB : PowerSeries.constantCoeff B ≠ 0) :
    PowerSeries.X * PowerSeries.derivative (A * B) * (A * B)⁻¹ =
      PowerSeries.X * PowerSeries.derivative A * A⁻¹ +
        PowerSeries.X * PowerSeries.derivative B * B⁻¹ := by
  rw [Derivation.leibniz, PowerSeries.mul_inv_rev]
  simp only [smul_eq_mul]
  have hAA : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel A hA
  have hBB : B * B⁻¹ = 1 := PowerSeries.mul_inv_cancel B hB
  calc
    PowerSeries.X * (A * PowerSeries.derivative B + B * PowerSeries.derivative A) *
        (B⁻¹ * A⁻¹)
      = (PowerSeries.X * PowerSeries.derivative A * A⁻¹) * (B * B⁻¹) +
          (PowerSeries.X * PowerSeries.derivative B * B⁻¹) * (A * A⁻¹) := by ring
    _ = PowerSeries.X * PowerSeries.derivative A * A⁻¹ +
          PowerSeries.X * PowerSeries.derivative B * B⁻¹ := by rw [hAA, hBB, mul_one, mul_one]

lemma logDeriv_finset_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℂ)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) ≠ 0) :
    PowerSeries.X * PowerSeries.derivative (∏ i ∈ s, f i) * (∏ i ∈ s, f i)⁻¹ =
      ∑ i ∈ s, PowerSeries.X * PowerSeries.derivative (f i) * (f i)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : PowerSeries.constantCoeff (f a) ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : PowerSeries.constantCoeff (∏ i ∈ s, f i) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [logDeriv_mul_eq ha0 hs0, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma logDeriv_inv_eq {A : PowerSeries ℂ} (hA : PowerSeries.constantCoeff A ≠ 0) :
    PowerSeries.X * PowerSeries.derivative A⁻¹ * (A⁻¹)⁻¹ =
      -(PowerSeries.X * PowerSeries.derivative A * A⁻¹) := by
  have h1 : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel A hA
  have hAinv0 : PowerSeries.constantCoeff A⁻¹ ≠ 0 := by
    rw [PowerSeries.constantCoeff_inv]
    exact inv_ne_zero hA
  have hzero : PowerSeries.X * PowerSeries.derivative (A * A⁻¹) * (A * A⁻¹)⁻¹ = 0 := by
    rw [h1, PowerSeries.derivative_one, mul_zero, zero_mul]
  rw [logDeriv_mul_eq hA hAinv0] at hzero
  exact eq_neg_of_add_eq_zero_right hzero

lemma geom_series_mul_one_sub (c : ℂ) {d K : ℕ} (_hd : 1 ≤ d) :
    (1 - PowerSeries.C c * PowerSeries.X ^ d) *
        (∑ r ∈ Finset.range (K + 1), PowerSeries.C (c ^ r) * PowerSeries.X ^ (r * d)) =
      1 - PowerSeries.C (c ^ (K + 1)) * PowerSeries.X ^ ((K + 1) * d) := by
  rw [sub_mul, one_mul, Finset.mul_sum]
  have hshift : (∑ r ∈ Finset.range (K + 1),
      PowerSeries.C c * PowerSeries.X ^ d * (PowerSeries.C (c ^ r) * PowerSeries.X ^ (r * d))) =
      ∑ r ∈ Finset.range (K + 1),
        PowerSeries.C (c ^ (r + 1)) * PowerSeries.X ^ ((r + 1) * d) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_mul_mul_comm, ← map_mul, ← pow_succ', ← pow_add, add_mul, one_mul, add_comm d (r * d)]
  rw [hshift, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun r => PowerSeries.C (c ^ r) * PowerSeries.X ^ (r * d)) (K + 1)]
  simp

lemma one_sub_inv_sub_trunc (c : ℂ) {d K : ℕ} (hd : 1 ≤ d) :
    PowerSeries.X ^ (K + 1) ∣
      ((1 - PowerSeries.C c * PowerSeries.X ^ d)⁻¹ -
        ∑ r ∈ Finset.range (K + 1), PowerSeries.C (c ^ r) * PowerSeries.X ^ (r * d)) := by
  let U : PowerSeries ℂ := 1 - PowerSeries.C c * PowerSeries.X ^ d
  let G : PowerSeries ℂ :=
    ∑ r ∈ Finset.range (K + 1), PowerSeries.C (c ^ r) * PowerSeries.X ^ (r * d)
  have hU0 : PowerSeries.constantCoeff U ≠ 0 := by
    have hd0 : d ≠ 0 := by omega
    simp [U, hd0]
  have hid : U⁻¹ - G = U⁻¹ * (1 - U * G) := by
    calc U⁻¹ - G = U⁻¹ * 1 - U⁻¹ * (U * G) := by
          rw [mul_one, ← mul_assoc, PowerSeries.inv_mul_cancel U hU0, one_mul]
      _ = U⁻¹ * (1 - U * G) := by ring
  rw [hid, geom_series_mul_one_sub c hd]
  have hsub : 1 - (1 - PowerSeries.C (c ^ (K + 1)) * PowerSeries.X ^ ((K + 1) * d)) =
      PowerSeries.C (c ^ (K + 1)) * PowerSeries.X ^ ((K + 1) * d) := by ring
  rw [hsub]
  have hdvd : (PowerSeries.X : PowerSeries ℂ) ^ (K + 1) ∣ PowerSeries.X ^ ((K + 1) * d) :=
    pow_dvd_pow (PowerSeries.X : PowerSeries ℂ) (Nat.le_mul_of_pos_right (K + 1) hd)
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdvd _) _

lemma coeff_one_sub_inv_mul_deriv (c : ℂ) {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    PowerSeries.coeff k
        (-(PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C c * PowerSeries.X ^ d) *
          (1 - PowerSeries.C c * PowerSeries.X ^ d)⁻¹)) =
      if d ∣ k then (d : ℂ) * c ^ (k / d) else 0 := by
  have hd_sub : PowerSeries.derivative (1 - PowerSeries.C c * PowerSeries.X ^ d) =
      -(PowerSeries.C (c * (d : ℂ)) * PowerSeries.X ^ (d - 1)) := by
    rw [map_sub, PowerSeries.derivative_one, zero_sub, PowerSeries.derivative_C_mul_X_pow]
  have hprod_X : (PowerSeries.X : PowerSeries ℂ) *
      (-(PowerSeries.C (c * (d : ℂ)) * PowerSeries.X ^ (d - 1))) =
      -(PowerSeries.C (d : ℂ) * (PowerSeries.C c * PowerSeries.X ^ d)) := by
    have hpow : (PowerSeries.X : PowerSeries ℂ) * PowerSeries.X ^ (d - 1) = PowerSeries.X ^ d := by
      have h1 : d - 1 + 1 = d := by omega
      rw [mul_comm, ← pow_succ, h1]
    rw [mul_neg, map_mul, mul_left_comm (PowerSeries.X : PowerSeries ℂ), hpow]
    ring
  rw [hd_sub, hprod_X, neg_mul, neg_neg]
  let U : PowerSeries ℂ := 1 - PowerSeries.C c * PowerSeries.X ^ d
  let G : PowerSeries ℂ :=
    ∑ r ∈ Finset.range (k + 1), PowerSeries.C (c ^ r) * PowerSeries.X ^ (r * d)
  have hdvd : PowerSeries.X ^ (k + 1) ∣ (U⁻¹ - G) := one_sub_inv_sub_trunc c (K := k) hd
  have hmod : PowerSeries.coeff k
      (PowerSeries.C (d : ℂ) * (PowerSeries.C c * PowerSeries.X ^ d) * U⁻¹) =
      PowerSeries.coeff k (PowerSeries.C (d : ℂ) * (PowerSeries.C c * PowerSeries.X ^ d) * G) := by
    have hsub_dvd : PowerSeries.X ^ (k + 1) ∣
        (PowerSeries.C (d : ℂ) * (PowerSeries.C c * PowerSeries.X ^ d) * U⁻¹ -
          PowerSeries.C (d : ℂ) * (PowerSeries.C c * PowerSeries.X ^ d) * G) := by
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right hdvd _
    have h0 := (PowerSeries.X_pow_dvd_iff.mp hsub_dvd) k (Nat.lt_succ_self k)
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  rw [hmod]
  have hG_expand : PowerSeries.C (d : ℂ) * (PowerSeries.C c * PowerSeries.X ^ d) * G =
      ∑ r ∈ Finset.range (k + 1),
        PowerSeries.C ((d : ℂ) * c ^ (r + 1)) * PowerSeries.X ^ ((r + 1) * d) := by
    dsimp [G]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc (PowerSeries.C (d : ℂ)), mul_mul_mul_comm (PowerSeries.C c)]
    rw [← map_mul, ← pow_succ', ← pow_add, add_mul, one_mul, add_comm d (r * d),
      ← mul_assoc, ← map_mul]
  rw [hG_expand, map_sum]
  simp_rw [← PowerSeries.monomial_eq_C_mul_X_pow, PowerSeries.coeff_monomial]
  split_ifs with hdiv
  · obtain ⟨m, hm⟩ := hdiv
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm; omega
    have hm_le : m - 1 < k + 1 := by
      have : m ≤ k := by nlinarith
      omega
    rw [Finset.sum_eq_single (m - 1)]
    · have hmd : ((m - 1) + 1) * d = k := by
        rw [Nat.sub_add_cancel hm_pos, hm, mul_comm]
      have hdiv_eq : k / d = m := by rw [hm, Nat.mul_div_cancel_left m hd]
      rw [ite_eq_left_iff.mpr fun h => absurd hmd.symm h, Nat.sub_add_cancel hm_pos, hdiv_eq]
    · intro r _ hrne
      have hne : (r + 1) * d ≠ k := by
        intro hkr
        have hrm : (r + 1) * d = m * d := by rw [hkr, hm, mul_comm]
        have : r + 1 = m := Nat.eq_of_mul_eq_mul_right hd hrm
        omega
      rw [ite_eq_right_iff.mpr fun h => absurd h.symm hne]
    · intro hm_mem
      exact absurd (Finset.mem_range.mpr hm_le) hm_mem
  · refine Finset.sum_eq_zero fun r _ => ?_
    have hne : (r + 1) * d ≠ k := by
      intro hkr
      exact hdiv ⟨r + 1, by rw [← hkr, mul_comm]⟩
    rw [ite_eq_right_iff.mpr fun h => absurd h.symm hne]

lemma coeff_logDeriv_congr_of_X_pow_dvd {A B : PowerSeries ℂ} {K : ℕ}
    (hA : PowerSeries.constantCoeff A ≠ 0) (hB : PowerSeries.constantCoeff B ≠ 0)
    (hdvd : PowerSeries.X ^ (K + 1) ∣ (A - B)) :
    ∀ k ≤ K,
      PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative A * A⁻¹) =
        PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative B * B⁻¹) := by
  intro k hk
  obtain ⟨Q, hQ⟩ := hdvd
  have hderiv_dvd : PowerSeries.X ^ (K + 1) ∣
      (PowerSeries.X * PowerSeries.derivative A - PowerSeries.X * PowerSeries.derivative B) := by
    have hAB : A - B = PowerSeries.X ^ (K + 1) * Q := hQ
    have hd : PowerSeries.derivative (A - B) =
        PowerSeries.derivative (PowerSeries.X ^ (K + 1) * Q) := congrArg _ hAB
    rw [map_sub, Derivation.leibniz, PowerSeries.derivative_X_pow] at hd
    simp only [smul_eq_mul, Nat.add_sub_cancel] at hd
    have hmulX : PowerSeries.X * PowerSeries.derivative A - PowerSeries.X * PowerSeries.derivative B =
        PowerSeries.X ^ (K + 1) *
          (PowerSeries.X * PowerSeries.derivative Q + (((K + 1 : ℕ) : ℂ)) • Q) := by
      have h1 : PowerSeries.X * (PowerSeries.derivative A - PowerSeries.derivative B) =
          PowerSeries.X * (PowerSeries.X ^ (K + 1) * PowerSeries.derivative Q +
            Q * (PowerSeries.C (((K + 1 : ℕ) : ℂ)) * PowerSeries.X ^ K)) := by
        rw [← hd]
      calc
        PowerSeries.X * PowerSeries.derivative A - PowerSeries.X * PowerSeries.derivative B
          = PowerSeries.X * (PowerSeries.derivative A - PowerSeries.derivative B) := by ring
        _ = PowerSeries.X * (PowerSeries.X ^ (K + 1) * PowerSeries.derivative Q +
              Q * (PowerSeries.C (((K + 1 : ℕ) : ℂ)) * PowerSeries.X ^ K)) := h1
        _ = PowerSeries.X ^ (K + 1) * PowerSeries.X * PowerSeries.derivative Q +
              PowerSeries.C (((K + 1 : ℕ) : ℂ)) * Q * (PowerSeries.X ^ K * PowerSeries.X) := by ring
        _ = PowerSeries.X ^ (K + 1) *
              (PowerSeries.X * PowerSeries.derivative Q + (((K + 1 : ℕ) : ℂ)) • Q) := by
              rw [← pow_succ, Algebra.smul_def, PowerSeries.algebraMap_eq]
              ring
    exact ⟨_, hmulX⟩
  have hinv_dvd : PowerSeries.X ^ (K + 1) ∣ (A⁻¹ - B⁻¹) := by
    have heq : A⁻¹ - B⁻¹ = -(A⁻¹ * B⁻¹ * (A - B)) := by
      calc A⁻¹ - B⁻¹ = A⁻¹ * 1 - 1 * B⁻¹ := by ring
        _ = A⁻¹ * (B * B⁻¹) - (A⁻¹ * A) * B⁻¹ := by
              rw [PowerSeries.mul_inv_cancel B hB, PowerSeries.inv_mul_cancel A hA]
        _ = -(A⁻¹ * B⁻¹ * (A - B)) := by ring
    rw [heq]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right ⟨Q, hQ⟩ _)
  have hfull_dvd : PowerSeries.X ^ (K + 1) ∣
      (PowerSeries.X * PowerSeries.derivative A * A⁻¹ -
        PowerSeries.X * PowerSeries.derivative B * B⁻¹) := by
    have hdiff : PowerSeries.X * PowerSeries.derivative A * A⁻¹ -
        PowerSeries.X * PowerSeries.derivative B * B⁻¹ =
        (PowerSeries.X * PowerSeries.derivative A - PowerSeries.X * PowerSeries.derivative B) * A⁻¹ +
          (PowerSeries.X * PowerSeries.derivative B) * (A⁻¹ - B⁻¹) := by ring
    rw [hdiff]
    exact dvd_add (dvd_mul_of_dvd_left hderiv_dvd _) (dvd_mul_of_dvd_right hinv_dvd _)
  have h0 := (PowerSeries.X_pow_dvd_iff.mp hfull_dvd) k (Nat.lt_succ_of_le hk)
  rw [map_sub, sub_eq_zero] at h0
  exact h0

lemma dvd_X_pow_prod_congr {ι : Type*} (s : Finset ι) (f g : ι → PowerSeries ℂ) (K : ℕ)
    (hfg : ∀ i ∈ s, PowerSeries.X ^ (K + 1) ∣ (f i - g i)) :
    PowerSeries.X ^ (K + 1) ∣ (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hrew : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [hrew]
    exact dvd_add
      (dvd_mul_of_dvd_left (hfg a (Finset.mem_insert_self a s)) _)
      (dvd_mul_of_dvd_right (ih fun i hi => hfg i (Finset.mem_insert_of_mem hi)) _)


end
end GHThree
