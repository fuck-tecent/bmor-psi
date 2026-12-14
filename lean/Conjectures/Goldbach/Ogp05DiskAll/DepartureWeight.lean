import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Factors
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai03

/-
SPDX-License-Identifier: Apache-2.0
Gaussian integer version of parts of OpenAI math, Family 007 at 231fff3d.
Adapted via the Goldbach-Proofs formalizations in DyadicChowlaOai007H1BaseBridge
and Ogp00ElliottAll.
-/
namespace GaussTrace
open GaussianChen Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

noncomputable def crudePaddingWeight (q : G) : ℝ := 4 ^ q.primeFactors.card

section MBoundsCrudeTraceWeights

open Finset

lemma crudePaddingWeight_exp_bound (q : G) (L : ℝ) (hL : 1 ≤ L)
    (hq : (q.primeFactors.card : ℝ) ≤ 100 * Real.log L) :
    crudePaddingWeight q ≤ Real.exp (200 * Real.log L) := by
  have hl : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlog2 : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    have heq : Real.log 4 = 2 * Real.log 2 := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using congrArg Real.log
        (show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num)
    linarith
  have hp : (q.primeFactors.card : ℝ) * Real.log 4 ≤ 200 * Real.log L := by
    calc
      _ ≤ (100 * Real.log L) * Real.log 4 :=
        mul_le_mul_of_nonneg_right hq (Real.log_nonneg (by norm_num))
      _ ≤ (100 * Real.log L) * 2 :=
        mul_le_mul_of_nonneg_left hlog4 (by positivity)
      _ = _ := by ring
  unfold crudePaddingWeight
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr hp

lemma crudePaddingFactors_exp_bound (R : ℕ) (q : Fin R → G) (L : ℝ)
    (hL : 1 ≤ L) (hq : ∀ i, ((q i).primeFactors.card : ℝ) ≤ 100 * Real.log L) :
    (∏ i, L * crudePaddingWeight (q i)) ≤ Real.exp (201 * R * Real.log L) := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hi (i : Fin R) : L * crudePaddingWeight (q i) ≤
      Real.exp (201 * Real.log L) := by
    calc
      _ ≤ L * Real.exp (200 * Real.log L) :=
        mul_le_mul_of_nonneg_left (crudePaddingWeight_exp_bound (q i) L hL (hq i)) hLp.le
      _ = Real.exp (201 * Real.log L) := by
        conv_lhs => lhs; rw [← Real.exp_log hLp]
        rw [← Real.exp_add]
        congr 1
        ring
  calc
    _ ≤ ∏ _i : Fin R, Real.exp (201 * Real.log L) :=
      prod_le_prod₀ (fun _ _ => by unfold crudePaddingWeight; positivity) (fun i _ => hi i)
    _ = Real.exp (201 * R * Real.log L) := by
      rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      congr 1
      ring

noncomputable def crudeTraceWeight (R S : ℕ) (q : Fin R → G) (L outer : ℝ) : ℝ :=
  outer * 2 ^ S * ∏ i, L * crudePaddingWeight (q i)

lemma crudeTraceWeight_nonneg (R S : ℕ) (q : Fin R → G) (L outer : ℝ)
    (hL : 0 ≤ L) (houter : 0 ≤ outer) :
    0 ≤ crudeTraceWeight R S q L outer := by
  unfold crudeTraceWeight crudePaddingWeight
  positivity

theorem crudeTraceWeight_exp_bound (R S : ℕ) (q : Fin R → G)
    (L outer Couter Csingle : ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L)
    (hR : (R : ℝ) ≤ 2 * L) (hS : (S : ℝ) ≤ Csingle * L * Real.log L)
    (hCouter : 0 ≤ Couter)
    (hext : outer ≤ Real.exp (Couter * L))
    (hq : ∀ i, ((q i).primeFactors.card : ℝ) ≤ 100 * Real.log L) :
    crudeTraceWeight R S q L outer ≤
      Real.exp ((Couter + Csingle + 402) * L * (Real.log L) ^ 2) := by
  have hpad := crudePaddingFactors_exp_bound R q L hL hq
  have hlog2 : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have htwo : (2 : ℝ) ^ S ≤ Real.exp (Csingle * L * (Real.log L) ^ 2) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hSpos : 0 ≤ Csingle * L * Real.log L := (Nat.cast_nonneg S).trans hS
    calc
      _ ≤ (S : ℝ) := by nlinarith
      _ ≤ Csingle * L * Real.log L := hS
      _ ≤ Csingle * L * (Real.log L) ^ 2 := by
        have ht := mul_le_mul_of_nonneg_left hlog hSpos
        nlinarith
  have hext' : outer ≤ Real.exp (Couter * L * (Real.log L) ^ 2) := by
    apply hext.trans
    apply Real.exp_le_exp.mpr
    have ht : 1 ≤ (Real.log L) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ Couter * L by positivity)]
  have hpad' : (∏ i, L * crudePaddingWeight (q i)) ≤
      Real.exp (402 * L * (Real.log L) ^ 2) := by
    apply hpad.trans
    apply Real.exp_le_exp.mpr
    have ht := mul_le_mul_of_nonneg_right hR (show 0 ≤ 201 * Real.log L by linarith)
    have hu := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 402 * L * Real.log L by positivity)
    nlinarith
  unfold crudeTraceWeight
  calc
    _ ≤ Real.exp (Couter * L * (Real.log L) ^ 2) *
        Real.exp (Csingle * L * (Real.log L) ^ 2) *
        Real.exp (402 * L * (Real.log L) ^ 2) := by
      apply mul_le_mul _ hpad' (by unfold crudePaddingWeight; positivity) (by positivity)
      exact mul_le_mul hext' htwo (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

end MBoundsCrudeTraceWeights

section MBoundsDepartureWeightBounds

open Finset

noncomputable def departureWeight {r : ℕ} (L : ℝ) (u : G → ℝ) (q : Fin r → G)
    (denom cutoff : Fin r → ℝ) : ℝ :=
  ∏ i, (L * u (q i) / denom i) * cutoff i

lemma departureWeight_nonneg {r : ℕ} (L : ℝ) (u : G → ℝ) (q : Fin r → G)
    (denom cutoff : Fin r → ℝ) (hL : 0 ≤ L) (hu : ∀ i, 0 ≤ u (q i))
    (hd : ∀ i, 0 ≤ denom i) (hc : ∀ i, 0 ≤ cutoff i) :
    0 ≤ departureWeight L u q denom cutoff := by
  apply prod_nonneg
  intro i _
  exact mul_nonneg (div_nonneg (mul_nonneg hL (hu i)) (hd i)) (hc i)

lemma departureWeight_le_crude {r : ℕ} (L : ℝ) (u : G → ℝ) (q : Fin r → G)
    (denom cutoff : Fin r → ℝ) (hL : 0 ≤ L)
    (hu : ∀ i, 0 ≤ u (q i)) (hub : ∀ i, u (q i) ≤ crudePaddingWeight (q i))
    (hd : ∀ i, 1 ≤ denom i) (hc : ∀ i, 0 ≤ cutoff i) (hcb : ∀ i, cutoff i ≤ 1) :
    departureWeight L u q denom cutoff ≤ ∏ i, L * crudePaddingWeight (q i) := by
  apply prod_le_prod₀
  · intro i _
    exact mul_nonneg (div_nonneg (mul_nonneg hL (hu i)) (by linarith [hd i])) (hc i)
  · intro i _
    calc
      _ ≤ (L * u (q i) / denom i) * 1 :=
        mul_le_mul_of_nonneg_left (hcb i)
          (div_nonneg (mul_nonneg hL (hu i)) (by linarith [hd i]))
      _ = L * u (q i) / denom i := mul_one _
      _ ≤ L * u (q i) := div_le_self (mul_nonneg hL (hu i)) (hd i)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hub i) hL

theorem departureWeight_designation_cost {r m S : ℕ}
    (L outer Couter Csingle : ℝ) (u : G → ℝ) (q : Fin r → G)
    (denom cutoff : Fin r → ℝ)
    (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L) (hr : (r : ℝ) ≤ 2 * L)
    (hS : ((m + S : ℕ) : ℝ) ≤ Csingle * L * Real.log L)
    (hCe : 0 ≤ Couter) (he : 0 ≤ outer)
    (hext : outer ≤ Real.exp (Couter * L))
    (hpad : ∀ i, ((q i).primeFactors.card : ℝ) ≤ 100 * Real.log L)
    (hu : ∀ i, 0 ≤ u (q i)) (hub : ∀ i, u (q i) ≤ crudePaddingWeight (q i))
    (hd : ∀ i, 1 ≤ denom i) (hc : ∀ i, 0 ≤ cutoff i) (hcb : ∀ i, cutoff i ≤ 1) :
    (outer * departureWeight L u q denom cutoff) * 2 ^ (m + S) ≤
      Real.exp ((Couter + Csingle + 402) * L * (Real.log L) ^ 2) := by
  apply le_trans _ (crudeTraceWeight_exp_bound r (m + S) q L outer Couter Csingle
    hL hlog hr hS hCe hext hpad)
  calc
    _ ≤ (outer * (∏ i, L * crudePaddingWeight (q i))) * 2 ^ (m + S) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left
        (departureWeight_le_crude L u q denom cutoff (by linarith) hu hub hd hc hcb) he
    _ = crudeTraceWeight r (m + S) q L outer := by
      unfold crudeTraceWeight
      ring

end MBoundsDepartureWeightBounds
