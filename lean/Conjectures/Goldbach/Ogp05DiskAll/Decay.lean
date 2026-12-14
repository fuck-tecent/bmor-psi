import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Crude
import Conjectures.Goldbach.Ogp00ElliottAll.Trace24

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

section MBoundsSingletonDecay

open Filter

lemma progression_factor_le_exp (N : ℕ) (H T D : ℝ)
    (hH : Real.exp T ≤ H) (hN : 141 * (1 + Real.log N) ≤ Real.exp D) :
    141 * (1 + Real.log N) / H ≤ Real.exp (D - T) := by
  have hHp : 0 < H := (Real.exp_pos _).trans_le hH
  calc
    _ = (141 * (1 + Real.log N)) * H⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ Real.exp D * Real.exp (-T) := by
      apply mul_le_mul hN _ (inv_nonneg.mpr hHp.le) (by positivity)
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hH
    _ = _ := by simp only [sub_eq_add_neg, Real.exp_add]

lemma eventually_singleton_progression_factor :
    ∀ᶠ L : ℝ in atTop, ∀ (N : ℕ) (H : ℝ), 1 ≤ N → (N : ℝ) ≤ Real.exp L →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      141 * (1 + Real.log N) / H ≤ Real.exp (2 * Real.log L - L ^ (199 / 200 : ℝ)) ∧
        141 * (1 + Real.log N) / H ≤ 1 := by
  have hs := (isLittleO_log_rpow_atTop (show 0 < (199 / 200 : ℝ) by norm_num)).bound
    (show 0 < (1 / 2 : ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop 1000, hs] with L hL hs
  intro N H hN hNL hH
  have hLp : 0 < L := by linarith
  have hl : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg hl, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hLp _)] at hs
  have hlogN : Real.log (N : ℝ) ≤ L := by
    have ht := Real.log_le_log (show (0 : ℝ) < N by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hN) hNL
    simpa only [Real.log_exp] using ht
  have hnum : 141 * (1 + Real.log N) ≤ Real.exp (2 * Real.log L) := by
    have he : Real.exp (2 * Real.log L) = L ^ (2 : ℕ) := by
      rw [show 2 * Real.log L = Real.log L + Real.log L by ring,
        Real.exp_add, Real.exp_log hLp]
      ring
    rw [he]
    nlinarith
  have hb := progression_factor_le_exp N H (L ^ (199 / 200 : ℝ)) (2 * Real.log L) hH hnum
  refine ⟨hb, hb.trans ?_⟩
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  linarith

theorem eventually_singleton_total (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (r N : ℕ) (H cost total : ℝ),
      L ^ (1 / 12 : ℝ) / 32 ≤ (r : ℝ) → (r : ℝ) ≤ L →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      141 * (1 + Real.log N) ≤ Real.exp (C * Real.log L) →
      0 ≤ cost → cost ≤ Real.exp (C * L * (Real.log L) ^ 2) →
      total ≤ cost * (141 * (1 + Real.log N) / H) ^ r →
      total ≤ Real.exp (-L ^ (21 / 20 : ℝ)) := by
  filter_upwards [eventually_singleton_decay C hC] with L hL
  intro r N H cost total hrlo hrhi hH hN hcost hcost' htotal
  have hHp : 0 < H := (Real.exp_pos _).trans_le hH
  have hnum : 0 ≤ 141 * (1 + Real.log N) := by
    by_cases hzero : N = 0
    · simp [hzero]
    · have hn : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hzero
      have hl := Real.log_nonneg hn
      linarith
  have hbase := progression_factor_le_exp N H (L ^ (199 / 200 : ℝ))
    (C * Real.log L) hH hN
  have hnonneg : 0 ≤ 141 * (1 + Real.log N) / H := by
    rw [show 141 * (1 + Real.log N) / H = (141 * (1 + Real.log N)) * H⁻¹ by
      rw [div_eq_mul_inv]]
    positivity
  apply htotal.trans
  calc
    _ ≤ cost * (Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hbase r) hcost
    _ ≤ Real.exp (C * L * (Real.log L) ^ 2) *
        (Real.exp (C * Real.log L - L ^ (199 / 200 : ℝ))) ^ r :=
      mul_le_mul_of_nonneg_right hcost' (by positivity)
    _ ≤ _ := hL r hrlo hrhi

end MBoundsSingletonDecay
section MWalksWitnessCatalogCost

open Finset
open scoped Classical

noncomputable def witnessCatalogCost (R T n M : ℕ) (VP VQ : ℝ) : ℝ :=
  ∑ t : Fin (T + 1), ∑ c : CrudeWordCode R t.val R,
    (Fintype.card (WitnessSystemData n M c.tupleClasses) : ℝ) *
      VP ^ Fintype.card c.tupleClasses *
      VQ ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses}

lemma witnessCatalogCost_nonneg (R T n M : ℕ) (VP VQ : ℝ)
    (hP : 0 ≤ VP) (hQ : 0 ≤ VQ) : 0 ≤ witnessCatalogCost R T n M VP VQ := by
  unfold witnessCatalogCost
  positivity

theorem witnessCatalogCost_exp_bound (R T n M : ℕ) (L C : ℝ)
    (hR : 1 ≤ R) (hL : 1 ≤ L) (hlog : 1 ≤ Real.log L)
    (hslots : (T : ℝ) ≤ C * R * Real.log L)
    (hT : (T : ℝ) + 1 ≤ L ^ (2 : ℕ)) (hRp : (R : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (hTM : T ≤ M + 1) (hnM : n ≤ M + 1) (hn : (n : ℝ) ≤ 4 * L)
    (hM : (M : ℝ) + 1 ≤ L ^ (2 : ℕ))
    (VP VQ : ℝ) (hP : 0 ≤ VP) (hQ : 0 ≤ VQ)
    (hPup : VP ≤ L ^ (2 : ℕ)) (hQup : VQ ≤ L ^ (2 : ℕ)) :
    witnessCatalogCost R T n M VP VQ ≤
      Real.exp (63 * L * (Real.log L) ^ 2 + (3 + 7 * C) * R * (Real.log L) ^ 2) := by
  have hU : 1 ≤ L ^ (2 : ℕ) := one_le_pow₀ hL
  have hmeta (t : Fin (T + 1)) (c : CrudeWordCode R t.val R) :
      (Fintype.card (WitnessSystemData n M c.tupleClasses) : ℝ) ≤
        Real.exp (63 * L * (Real.log L) ^ 2) := by
    apply card_witnessSystemData_scale n M c.tupleClasses L hL hlog _ hnM hn hM
    have hc := c.class_count_le_slots
    exact (Nat.le_add_right _ _).trans (hc.trans (by omega))
  calc
    _ ≤ ∑ t : Fin (T + 1), ∑ c : CrudeWordCode R t.val R,
        Real.exp (63 * L * (Real.log L) ^ 2) * (L ^ (2 : ℕ)) ^ T := by
      apply sum_le_sum
      intro t _
      apply sum_le_sum
      intro c _
      have hmass := (c.class_mass_le hP hQ hPup hQup hU).trans
        (pow_le_pow_right₀ hU (show t.val ≤ T by omega))
      calc
        _ = (Fintype.card (WitnessSystemData n M c.tupleClasses) : ℝ) *
            (VP ^ Fintype.card c.tupleClasses *
              VQ ^ Fintype.card {z : c.usedClasses // z ∉ c.tupleClasses}) := by ring
        _ ≤ _ := mul_le_mul (hmeta t c) hmass (by positivity) (by positivity)
    _ = Real.exp (63 * L * (Real.log L) ^ 2) *
        ((∑ t : Fin (T + 1), (Fintype.card (CrudeWordCode R t.val R) : ℝ)) *
          (L ^ (2 : ℕ)) ^ T) := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [sum_mul, mul_sum]
      apply sum_congr rfl
      intro t _
      ring
    _ ≤ Real.exp (63 * L * (Real.log L) ^ 2) *
        Real.exp ((3 + 7 * C) * R * (Real.log L) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      convert crude_numerical_cost_exp_bound R T 2 L C (L ^ (2 : ℕ)) hR
        (zero_lt_one.trans_le hL) hlog hslots hT hRp hU le_rfl using 1
      congr 1
      ring
    _ = _ := (Real.exp_add _ _).symm

end MWalksWitnessCatalogCost

section MBoundsEncodedWitnessDecay

open Finset Filter
open scoped Classical

theorem eventually_encoded_witness_decay (C Cw : ℝ) (hC : 0 ≤ C) (hCw : 0 ≤ Cw) :
    ∀ᶠ L : ℝ in atTop, ∀ (R T n K M mainLength : ℕ) (h : G) (s J H B : ℕ)
      (start len : Fin n → ℕ) (P Q : Finset G) (supply : G → G → Prop) (W : ℝ),
      1 ≤ R → (R : ℝ) ≤ 4 * L → R ≤ M →
      (T : ℝ) ≤ C * R * Real.log L →
      (T : ℝ) + 1 ≤ L ^ (2 : ℕ) → (R : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      T ≤ M + 1 → n ≤ M + 1 → (n : ℝ) ≤ 4 * L → (M : ℝ) + 1 ≤ L ^ (2 : ℕ) →
      8 * K ≤ n → L ^ (1 / 12 : ℝ) / 32 ≤ (K : ℝ) → (K : ℝ) ≤ L →
      (∀ p ∈ P, IsPrimaryPrime p) → 1 ≤ primeHarmonicMass P →
      primeHarmonicMass P ≤ L ^ (2 : ℕ) → primeHarmonicMass Q ≤ L ^ (2 : ℕ) →
      1 ≤ B → (B : ℝ) ≤ Real.exp L →
      (∀ p ∈ P, H ≤ gnorm p) → (∀ p ∈ P, gnorm p ≤ B) →
      Real.exp (L ^ (199 / 200 : ℝ)) ≤ H →
      0 ≤ W → W ≤ Real.exp (Cw * L * (Real.log L) ^ 2) →
      W * (∑ e : PrimeWordEncoding R T P Q,
        if e.Witnesses n mainLength start len h s J supply then e.weight else 0) ≤
          Real.exp (-L ^ (21 / 20 : ℝ)) := by
  let A := 63 + Cw + 4 * (3 + 7 * C)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA2 : 2 ≤ A := by dsimp [A]; linarith
  filter_upwards [eventually_ge_atTop (1000 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_singleton_progression_factor, eventually_singleton_total A hA]
      with L hL hlog hfactor hdecay
  intro R T n K M mainLength h s J H B start len P Q supply W
    hR hRL hRM hslots hT hRp hTM hnM hn hM hsize hKlo hKhi hP hV hPup hQup
    hB hBexp hlo hhi hH hW hWup
  have hLp : 0 < L := by linarith
  have hHp : (0 : ℝ) < H := (Real.exp_pos _).trans_le hH
  have hHN : 0 < H := by exact_mod_cast hHp
  have hraw := encoded_witness_sum_le R T n K M mainLength h s J start len P Q supply
    hRM (by omega) hP hV H B hHN hB hlo hhi (hfactor B H hB hBexp hH).2
  have hcost : W * witnessCatalogCost R T n M (primeHarmonicMass P) (primeHarmonicMass Q) ≤
      Real.exp (A * L * (Real.log L) ^ 2) := by
    have hb := witnessCatalogCost_exp_bound R T n M L C hR (by linarith) hlog
      hslots hT hRp hTM hnM hn hM (primeHarmonicMass P) (primeHarmonicMass Q)
      (by unfold primeHarmonicMass; positivity) (by unfold primeHarmonicMass; positivity) hPup hQup
    have hr := mul_le_mul_of_nonneg_right hRL
      (show 0 ≤ (3 + 7 * C) * (Real.log L) ^ 2 by positivity)
    calc
      _ ≤ Real.exp (Cw * L * (Real.log L) ^ 2) *
          Real.exp (63 * L * (Real.log L) ^ 2 + (3 + 7 * C) * R * (Real.log L) ^ 2) :=
        mul_le_mul hWup hb (witnessCatalogCost_nonneg _ _ _ _ _ _
          (by unfold primeHarmonicMass; positivity) (by unfold primeHarmonicMass; positivity))
          (Real.exp_pos _).le
      _ = Real.exp (Cw * L * (Real.log L) ^ 2 +
          (63 * L * (Real.log L) ^ 2 + (3 + 7 * C) * R * (Real.log L) ^ 2)) :=
        (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [A]; nlinarith)
  have hlogB : Real.log (B : ℝ) ≤ L := by
    have hb := Real.log_le_log (show (0 : ℝ) < B by exact_mod_cast (by omega : 0 < B)) hBexp
    simpa only [Real.log_exp] using hb
  have hnum : 141 * (1 + Real.log B) ≤ Real.exp (A * Real.log L) := by
    have he : Real.exp (2 * Real.log L) = L ^ (2 : ℕ) := by
      rw [show 2 * Real.log L = Real.log L + Real.log L by ring,
        Real.exp_add, Real.exp_log hLp]
      ring
    calc
      _ ≤ L ^ (2 : ℕ) := by nlinarith
      _ = Real.exp (2 * Real.log L) := he.symm
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA2 (by linarith))
  apply hdecay K B H (W * witnessCatalogCost R T n M (primeHarmonicMass P) (primeHarmonicMass Q))
    _ hKlo hKhi hH hnum (mul_nonneg hW (witnessCatalogCost_nonneg _ _ _ _ _ _
      (by unfold primeHarmonicMass; positivity) (by unfold primeHarmonicMass; positivity))) hcost
  have hb := mul_le_mul_of_nonneg_left hraw hW
  simpa only [witnessCatalogCost, mul_assoc] using hb

end MBoundsEncodedWitnessDecay
